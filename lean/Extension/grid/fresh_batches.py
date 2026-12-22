"""Optional fresh replay of the complete import closure of each grid batch.

Each batch covers 128 consecutive tiles. This step also replays Init, GridData
and GridEngine in each of the 118 fresh environments. It supplements the
individual module replays in the full proof.
"""
from __future__ import annotations

import concurrent.futures as futures
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import assemble
from assemble import pc, require
import proof_records as rec

INDEX = assemble.ROOT / "verification/grid-fresh.tsv"
HEADER = "batch\tstart\tend\tmodules_sha256\treplay"


def groups(report):
    """Bind each fresh replay to the original sixteen leaf rows and their parent."""
    text = report.decode("ascii")
    rec.verify(text)
    rows = [line.split("\t") for line in text.splitlines()[1:]]
    size = assemble.GROUP
    return [rows[i*size:(i+1)*size] + [rows[pc.N+i]] for i in range(assemble.BATCHES)]


def check_files(work, rows):
    for row in rows:
        name, left, right, slices, jobs, digest, _, _ = row
        actual = rec.observed(work, name, int(left), int(right), digest, int(slices), int(jobs))
        require(list(map(str, actual)) == row, "artifact or replay record mismatch " + name)


def entry(rows):
    source = "".join("\t".join(r) + "\n" for r in rows).encode("ascii")
    name, left, right = rows[-1][:3]
    msg = f"replaying {name} with --fresh"
    return "\t".join([name, left, right, pc.digest(source), msg])


def replay(work, bindir, rows):
    name = rows[-1][0]
    check_files(work, rows)
    args = [bindir / ("leanchecker" + pc.EXE), "-v", "--fresh", name]
    msg = assemble.run(work, bindir, args, work / "olean")
    require(msg.strip() == f"replaying {name} with --fresh", "unexpected output for " + name)
    check_files(work, rows)
    print("FRESH", name, flush=True)
    return entry(rows)


def verify(report, data):
    expected = [HEADER, *(entry(g) for g in groups(report))]
    require(data.decode("ascii").splitlines() == expected, "incomplete or stale fresh replay record")
    return len(expected)-1


def full(work, bindir, jobs, report):
    rows = groups(report)
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        checks = [pool.submit(replay, work, bindir, group) for group in rows]
        try:
            out = [check.result() for check in checks]
        except BaseException:
            for check in checks:
                check.cancel()
            raise
    data = ("\n".join([HEADER, *out]) + "\n").encode("ascii")
    print("PASS fresh grid batches", verify(report, data), flush=True)
    return data


if __name__ == "__main__":
    print("PASS fresh batch records", verify(rec.INDEX.read_bytes(), INDEX.read_bytes()))
