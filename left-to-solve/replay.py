"""Replay the Pollock chain against the pinned Left to Solve targets.

Usage and scope of each mode are given in README.md in this directory.
Inputs fetched from upstream must match the recorded SHA-256 digests.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXT = ROOT / "lean/Extension"
sys.dont_write_bytecode = True
sys.path.insert(0, str(EXT))
import check as project

BASE = project.base
PIN = "5fad2f1591880d13e2e12b8f40873fb7fee12ded"
UPSTREAM = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + PIN + "/"
R2 = "oeis-a282349.R1.H2.R1.H2.R2"
R3 = R2 + ".H3.R1"
MODULES = ["oeis-a282349", "oeis-a131280", "oeis-a282349.R1",
           "oeis-a282349.R1.H2.R1", R2, R3]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(src):
    return hashlib.sha256(src).hexdigest()


def as_lf(data):
    return data.replace(b"\r\n", b"\n")


def module_name(ident):
    folder = "OMAReductions.R_" if "." in ident else "OMAStatements.S_"
    return folder + re.sub("[^A-Za-z0-9]", "_", ident)


def load_inputs(args):
    manifest = json.loads((HERE / "inputs.json").read_bytes())
    require(manifest["upstream"] == PIN, "Inconsistent upstream revision")
    sources = {}
    for group in ["upstream_files", "local_files"]:
        for path, hash_value in manifest[group].items():
            require(not Path(path).is_absolute() and ".." not in Path(path).parts
                    and path not in sources, "Unexpected path " + path)
            if group == "local_files":
                raw = (HERE / path).read_bytes()
            elif args.oma:
                raw = (args.oma / path).read_bytes()
            else:
                print("GET", path, flush=True)
                with urllib.request.urlopen(UPSTREAM + path, timeout=90) as response:
                    raw = response.read(1048577)
            raw = as_lf(raw)
            require(digest(raw) == hash_value, "Hash mismatch in " + path)
            sources[path] = raw.decode("utf-8")
    return sources, manifest


def compose(sources):
    # The two pre-existing finite steps retain the attribution in their sources.
    # The other five solutions are the individual files in proofs/.
    items = [
        ("Base", "proofs/oeis-a282349.R1.H1.lean"),
        ("Small", "proofs/oeis-a282349.R1.H2.R1.H1.lean"),
        ("Five", "proofs/" + R2 + ".H1.lean"),
        ("Forms", "proofs/" + R2 + ".H2.lean"),
        ("Period", "proofs/" + R3 + ".H1.lean"),
        ("Digits", "proofs/" + R3 + ".H2.lean"),
        ("Uniform", "proofs/" + R3 + ".H3.lean"),
    ]
    pieces = ["import " + module_name(R3), "import " + module_name("oeis-a131280"), "",
              "-- Local composition, with disjoint namespaces for the individual PRs."]
    for name, path in items:
        src = sources[path]
        require(src.count("theorem OMA.solution :") == 1, "Missing solution " + path)
        body = re.sub(r"(?m)^import \S+\n", "", src)
        body = body.replace("theorem OMA.solution :", "theorem result :")
        ns = "LtsCheck" + name
        pieces.append("\n-- " + path + " (sha256 " + digest(src.encode()) + ")\nnamespace "
                      + ns + "\n" + body + "\nend " + ns + "\n")
    pieces.append(sources["Assembly.lean"])
    return ("\n".join(pieces).rstrip() + "\n").encode()


def audit(messages, names):
    for name in names:
        pattern = re.compile(re.escape("'" + name + "' depends on axioms: [") + r"([^\]]+)\]")
        reports = [m for msg in messages if (m := pattern.fullmatch(msg["data"].strip()))]
        require(len(reports) == 1, "Missing or ambiguous axiom report for " + name)
        used = {x.strip() for x in reports[0][1].split(",")}
        require(used <= ALLOWED, "Unexpected axioms for " + name + " " + repr(used))
        print("PASS", name, sorted(used), flush=True)


def compile_module(tool, env, out, name, source, statement=False, keep_object=True):
    rel = Path(*name.split("."))
    src = out / rel.with_suffix(".lean")
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(source)
    obj = rel.with_suffix(".olean")
    flags = ["-j1", "-DElab.async=false", "--json", "-R", "."]
    if keep_object:
        flags.extend(["-o", obj])
    run = subprocess.run([tool / ("lean" + BASE.EXE), *flags, rel.with_suffix(".lean")],
                         cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        sys.stderr.write(run.stdout.decode("utf-8", "replace")[:4000])
        raise RuntimeError(f"Lean failed on {name} with exit code {run.returncode}")
    messages = [json.loads(line) for line in run.stdout.decode().splitlines() if line.strip()]
    for msg in messages:
        if msg["severity"] == "information":
            continue
        # Only catalogue statement modules declare the unproved target.
        require(statement and msg["severity"] == "warning" and "uses " in msg["data"]
                and "sorry" in msg["data"], name + " " + msg["data"])
    print("COMPILED", name, flush=True)
    return messages


def compile_chain(sources, assembled, tool, env, out, need_grid):
    for ident in MODULES:
        statement = "." not in ident
        filename = ("statements/" if statement else "reductions/") + ident + ".lean"
        compile_module(tool, env, out, module_name(ident), sources[filename].encode(), statement)
    messages = compile_module(tool, env, out, "LtsAssembly", assembled, keep_object=need_grid)
    audit(messages, ["LtsAssembly.from_residual", "LtsAssembly.second_from_residual"])
    print("The two implications from the residual grid have been checked.", flush=True)


def build_grid(args, tool, env, out):
    """Use the project's grid generator and ordinary independent Lean replays."""
    project.sources()
    (out / "ThreeSquaresLib").mkdir()
    for folder, modules in [(BASE.LEAN, BASE.CONFIG["modules"]), (EXT, project.EXTRA)]:
        for name in modules:
            src = folder / (name + ".lean")
            obj = out / (name + ".olean")
            print("COMPILE", name, flush=True)
            log = BASE.execute([tool / ("lean" + BASE.EXE), "-j1", "-DElab.async=false",
                                "-R", folder, "-o", obj, src], env)
            require("warning:" not in log, "Warning compiling " + name + "\n" + log)
    sys.path.insert(0, str(EXT / "grid"))
    import assemble
    import proof_records

    grid = out / "grid"
    # The generated files need only Init, GridData and GridEngine.
    previous = os.environ.copy()
    try:
        os.environ.update(env)
        os.environ["LEAN_PATH"] = str(out)
        assemble.full(grid, tool, args.jobs, args.proof_cache, args.cc)
        report = proof_records.collect(grid)
        counts = proof_records.verify(report.decode("ascii"))
        require(counts["tiles"] == 15104 and counts["pieces"] == 1888,
                "Incomplete grid replay")
        print("GRID", counts, flush=True)
    finally:
        os.environ.clear()
        os.environ.update(previous)
    return grid / "olean"


def check_final(sources, tool, env, out):
    guard = sources["tools/oma_guard.lean"].removeprefix("import Lean\n")
    replay = sources["GridToResidual.lean"]
    index = replay.index("namespace PollockReverse")
    text = replay[:index] + guard + "\n" + replay[index:]
    checks = {
        "PollockReplay.residual": "OMA." + module_name(R3).split(".")[1] + ".H4",
        "PollockReplay.cover": "OMA." + module_name(R2).split(".")[1] + ".H3",
        "PollockReplay.first": "@OMA.S_oeis_a282349.main",
        "PollockReplay.second": "@OMA.S_oeis_a131280.main",
    }
    lines = []
    for name, target in checks.items():
        text += "\n#oma_guard proof " + name + " " + target + "\n"
        lines.append(text.count("\n"))
        text += "#print axioms _root_." + name + "\n"
    messages = compile_module(tool, env, out, "LtsReplay", text.encode(), keep_object=False)
    for name, pos in zip(checks, lines):
        hits = [m for m in messages if m.get("fileName") == "LtsReplay.lean"
                and m.get("pos") == {"line": pos, "column": 0}
                and m.get("severity") == "information" and m.get("data") == "OMA guard: ok"]
        require(len(hits) == 1, "Missing OMA guard result for " + name)
    audit(messages, checks)
    print("PASS residual grid, original H3 and both catalogue statements", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    upstream = parser.add_mutually_exclusive_group(required=True)
    upstream.add_argument("--oma", type=Path, help="Local upstream source directory at the pinned revision")
    upstream.add_argument("--fetch", action="store_true", help="Fetch only the pinned public Lean files")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources-only", action="store_true", help="Verify file identities without Lean")
    mode.add_argument("--through-residual", action="store_true", help="Prove the implications from H4")
    mode.add_argument("--full", action="store_true", help="Rebuild the grid and discharge H4")
    parser.add_argument("--mathlib", type=Path, default=BASE.LEAN / ".lake/packages/mathlib")
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--tmp", type=Path)
    parser.add_argument("--proof-cache", type=Path, help="Cache of proposed sources, always compiled again")
    parser.add_argument("--cc", help="C11 compiler with signed 128-bit integers")
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Use a positive job count and keep Python assertions enabled")
    sources, manifest = load_inputs(args)
    assembled = compose(sources)
    require(digest(assembled) == manifest["assembly_sha256"], "Assembly differs")
    print("PASS source hashes and deterministic assembly", digest(assembled), flush=True)
    if args.sources_only:
        return
    tool, libs = BASE.dependencies(args)
    with tempfile.TemporaryDirectory(prefix="pollock-lts-", dir=args.tmp) as name:
        out = Path(name).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"], LEAN_SYSROOT=str(tool.parent),
                   LEAN_NUM_THREADS="1", MIMALLOC_PURGE_DELAY="0", MIMALLOC_EAGER_COMMIT="0",
                   MIMALLOC_ARENA_EAGER_COMMIT="0", TEMP=str(out), TMP=str(out), TMPDIR=str(out))
        compile_chain(sources, assembled, tool, env, out, args.full)
        if args.full:
            obj = build_grid(args, tool, env, out)
            env["LEAN_PATH"] = str(obj) + os.pathsep + env["LEAN_PATH"]
            check_final(sources, tool, env, out)
        else:
            print("Conditional check only. Use --full to prove the residual grid.", flush=True)


if __name__ == "__main__":
    main()
