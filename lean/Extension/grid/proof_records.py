"""Check the text and verification records for the finite covering proof."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import assemble
from assemble import pc, require

INDEX = assemble.ROOT / "verification" / "grid-checks.tsv"
FIELDS = "module start end slices jobs source_sha256 artifacts_sha256 replay".split()

# Read only the three permitted constructions for packed data.
HEX = re.compile(rb"0x[0-9a-f]+")
SHIFT = re.compile(rb"\) ([1-9][0-9]*)\)")


def numeral(data, i):
    if data.startswith(b"0x", i):
        match = HEX.match(data, i)
        require(match is not None, "expected a hexadecimal numeral")
        return match.end()
    head, mid = b"Nat.lor (", b") (Nat.shiftLeft ("
    require(data.startswith(head, i), "unexpected expression in packed data")
    i = numeral(data, i+len(head))
    require(data.startswith(mid, i), "expected a high limb")
    i = numeral(data, i+len(mid))
    m = SHIFT.match(data, i)
    require(m is not None and int(m[1]) % 16384 == 0, "unexpected shift")
    return m.end()


def inspect_text(n, data):
    """Match the full template, including every proof term, without invoking Lean."""
    name = pc.title(n)
    lines = iter(data.split(b"\n"))

    def expect(s=""):
        require(next(lines, None) == s.encode(), f"unexpected declaration in {name}")

    def packed(end):
        line = next(lines)
        require(line.startswith(b"  ") and line[numeral(line, 2):] == end.encode(),
                f"invalid packed data in {name}")

    for s in ("module", "public import GridEngine", "set_option maxHeartbeats 400000000",
              "set_option maxRecDepth 65536", "namespace Octahedral.Grid", ""):
        expect(s)
    lo = n * pc.WIDTH
    hi = lo + pc.WIDTH
    slices, jobs = 0, 0
    for t in range(lo, hi):
        row = next(lines)
        ids = []
        while row.startswith(b"private noncomputable def s"):
            label = f"part{t}_{len(ids)}"
            prefix = f"private noncomputable def s{label} : Slice := (".encode()
            require(row.startswith(prefix) and row.endswith(b",") and
                    row[len(prefix):-1].isdigit(), f"invalid slice in {name}")
            count = int(row[len(prefix):-1])
            require(0 < count <= 200, f"unexpected slice size in {name}")
            slices += 1
            jobs += count
            ids.append(label)
            packed(")")
            expect()
            expect(f"private noncomputable def e{label} : Evidence := ⟨")
            for end in (",", ",", ",", "⟩"):
                packed(end)
            expect()
            expect(f"private theorem ok{label} : Checked s{label} := ⟨e{label},by decide +kernel⟩")
            expect()
            row = next(lines)
        require(ids and row == f"public theorem tile{t} : Tile {t} :=".encode(), name)
        term = "AllChecked.nil"
        for tag in reversed(ids):
            term = f"(AllChecked.cons ok{tag} {term})"
        values = ", ".join("s"+tag for tag in ids)
        expect(f"  ⟨[{values}],{term},by decide +kernel⟩")
        expect()
    expect(f"public theorem piece{n} : Tiles {lo} {hi} :=")
    expect("  " + pc.join_terms([f"(oneTile tile{i})" for i in range(lo, hi)]))
    expect()
    expect()
    expect("end Octahedral.Grid")
    expect()
    require(next(lines, None) is None, f"trailing data in {name}")
    return slices, jobs


def read_piece(work, n):
    archive, report = pc.part(n, work)
    info = json.loads(report.read_bytes())
    name, lo = pc.title(n), n * pc.WIDTH
    require((info["module"], info["start"], info["end"]) ==
            (name, lo, lo+pc.WIDTH), f"wrong interval for {name}")
    blob = archive.read_bytes()
    require(pc.digest(blob) == info["archive"], f"archive digest differs for {name}")
    source = zlib.decompress(blob)
    digest = pc.digest(source)
    require(digest == info["source"], f"source digest differs for {name}")
    slices, jobs = inspect_text(n, source)
    stats = info["stats"]
    require(len(stats) == slices and sum(t[0] for t in stats) == jobs,
            f"incorrect data counts for {name}")
    return digest, slices, jobs


def ranges():
    """List the expected range, imports and proof for every non-leaf module."""
    g = assemble.GROUP
    for b in range(assemble.BATCHES):
        ids = range(g*b, g*(b+1))
        yield (f"GridBatch{b:03d}", ids.start*pc.WIDTH, ids.stop*pc.WIDTH,
               [pc.title(i) for i in ids], f"batch{b}", [f"piece{i}" for i in ids])
    ids = range(assemble.BATCHES)
    yield ("GridCertificate", 0, pc.COUNT, [f"GridBatch{b:03d}" for b in ids],
           "all_tiles", [f"batch{b}" for b in ids])


def expected_range(lo, hi, imports, stmt, terms):
    text = ["module", *["public import " + m for m in imports], "",
            "set_option autoImplicit false", "namespace Octahedral.Grid", "",
            f"public theorem {stmt} : Tiles {lo} {hi} :=",
            "  " + pc.join_terms(terms), "", "end Octahedral.Grid", ""]
    return pc.digest("\n".join(text).encode())


def observed(work, name, lo, hi, digest, slices=0, jobs=0):
    """Tie an actual replay to the source and the complete set of compiled files."""
    log = work / "log" / (name + ".json")
    info = json.loads(log.read_bytes())
    require((info["source"], info["module"]) == (digest, name), f"compile mismatch {name}")
    if not slices:
        require((info["start"], info["end"]) == (lo, hi), f"wrong range {name}")
        require(pc.file_hash(work / "generated" / (name + ".lean")) == digest, name)
    artifacts = info["artifacts"]
    for suffix in (".olean", ".olean.server", ".olean.private"):
        require(name + suffix in artifacts, f"missing compiled proof in {name}")
    for fn, sha in artifacts.items():
        require(fn.startswith(name + ".") and re.fullmatch(r"[A-Za-z0-9.]+", fn) and
                pc.file_hash(work / "olean" / fn) == sha, f"changed compiled file {fn}")
    replay = json.loads((work / "replay" / (name + ".json")).read_bytes())
    require(replay["checked"] == pc.file_hash(log) and replay["module"] == name and
            replay["result"] == "replaying " + name, f"replay mismatch for {name}")
    objhash = pc.digest(json.dumps(artifacts, sort_keys=True, separators=(",", ":")).encode())
    return [name, lo, hi, slices, jobs, digest, objhash, replay["result"]]


def collect(work):
    """Return an optional, machine-specific report from a completed full run."""
    ledger = assemble.ledger()
    rows = [FIELDS]
    for n in range(pc.N):
        name, lo = pc.title(n), n*pc.WIDTH
        digest, slices, jobs = read_piece(work, n)
        require(digest == ledger[name], name)
        rows.append(observed(work, name, lo, lo+pc.WIDTH, digest, slices, jobs))
    for name, lo, hi, imports, stmt, terms in ranges():
        rows.append(observed(work, name, lo, hi, expected_range(lo, hi, imports, stmt, terms)))
    data = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    verify(data)
    return data.encode("ascii")


def verify(data):
    """Check report structure and agreement with the independent source ledger.

    This reads records only. To verify proofs use check.py --full instead.
    """
    ledger = assemble.ledger()
    records = data.splitlines()
    require(records[0].split("\t") == FIELDS, "report header mismatch")
    require((pc.N, pc.WIDTH, pc.COUNT, assemble.GROUP, assemble.BATCHES) ==
            (1888, 8, 15104, 16, 118), "unexpected grid dimensions")
    require(len(records) == 1+pc.N+assemble.BATCHES+1, "incomplete replay log")
    items = iter(records[1:])

    def check(name, lo, hi, digest):
        module, start, end, slices, jobs, source, art, replay = next(items).split("\t")
        require((module, int(start), int(end), source) == (name, lo, hi, digest) and
                replay == "replaying " + name and re.fullmatch(r"[a-f0-9]{64}", art),
                f"inconsistent record for {name}")
        return int(slices), int(jobs)

    total_slices = total_jobs = 0
    for i in range(pc.N):
        name = pc.title(i)
        slices, jobs = check(name, pc.WIDTH*i, pc.WIDTH*(i+1), ledger[name])
        require(pc.WIDTH <= slices <= jobs <= 200*slices, f"unexpected counts for {name}")
        total_slices += slices
        total_jobs += jobs
    for name, lo, hi, imports, stmt, terms in ranges():
        require(check(name, lo, hi, expected_range(lo, hi, imports, stmt, terms)) == (0, 0), name)
    return dict(tiles=pc.COUNT, pieces=pc.N, batches=assemble.BATCHES, modules=len(records)-1,
                slices=total_slices, jobs=total_jobs)


if __name__ == "__main__":
    print("PASS grid records", verify(INDEX.read_text("ascii")))
