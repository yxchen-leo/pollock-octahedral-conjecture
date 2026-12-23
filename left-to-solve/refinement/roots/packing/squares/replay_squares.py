"""Replay the adaptive square partition for Pollock's octahedral conjecture."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE), str(HERE.parent)]
import replay_packing as earlier
import squares

base = earlier.base
R7 = earlier.R6 + ".H3.R1"
MODULE = base.module_name(R7)
NS = "OMA." + MODULE.split(".")[1]


def inputs(args):
    src, assembly, fixed, parent, reduction, _, full = earlier.material(args)
    index = json.loads((HERE / "inputs.json").read_bytes())
    expected = {"SquareBudget.lean", "SquareGeometry.lean", "SquareLift.lean",
                "squares.py", "reductions/" + R7 + ".lean"}
    expected.update("proofs/" + R7 + ".H" + n + ".lean" for n in ("1", "2"))
    base.require(set(index["files"]) == expected, "Unexpected square source list")
    local = {}
    for path, digest in index["files"].items():
        raw = base.as_lf((HERE / path).read_bytes())
        base.require(base.digest(raw) == digest, "Hash mismatch in " + path)
        local[path] = raw.decode()
    marker = "theorem PollockPacking.byTiles"
    name = "-- Step " + earlier.R6 + ".H1"
    close = "namespace " + earlier.NS
    base.require(all(full.count(item) == 1 for item in (marker, name, close)), "Unexpected helper layout")
    head = full.split(marker, 1)[0].replace("import GridCertificate\n", "").rstrip()
    helper = full[full.index(name):full.index(close)].rstrip()
    prelude = head + "\n\n" + helper + "\n"
    base.require("GridCertificate" not in prelude and "all_tiles" not in prelude,
                 "Old pointwise proof in the new assembly")
    base.require(base.digest(prelude.encode()) == index["prelude"], "Wrong prelude")
    checks = [(earlier.earlier.earlier.MODULE, fixed), (earlier.earlier.MODULE, parent),
              (earlier.MODULE, reduction), (MODULE, local["reductions/" + R7 + ".lean"])]
    print("PASS square input digests and shared prelude", flush=True)
    return src, assembly, checks, local, full, prelude, index


def audit_program(src, local, previous, full):
    text = "import " + MODULE + "\n"
    if full:
        text = "import SquareLift\nimport SquareAll\n" + text
    text += src["tools/oma_guard.lean"].removeprefix("import Lean\n") + "\n"
    for n in ("1", "2"):
        block = local["proofs/" + R7 + ".H" + n + ".lean"]
        start, body = block.split("\n", 1)
        base.require(start == "import " + MODULE and body.count("theorem OMA.solution") == 1,
                     "Unexpected square step " + n)
        text += "\n" + body.replace("theorem OMA.solution", "theorem PollockSquares.step" + n) + "\n"
    text += (f"\ntheorem PollockSquares.from_cells (cover : {NS}.H3) : {earlier.NS}.H3 :=\n"
             f"  {NS}.main PollockSquares.step1 PollockSquares.step2 cover\n\n")
    if full:
        text += (f"theorem PollockSquares.cells : {NS}.H3 :=\n"
                 "  PollockBlocks.disjoint_cells Octahedral.Grid.Squares.allSquares\n\n"
                 f"theorem PollockSquares.packed : {earlier.NS}.H3 :=\n"
                 "  PollockSquares.from_cells PollockSquares.cells\n\n")
        tail = previous[previous.index("theorem PollockPacking.lift :"):]
        text += tail.replace("PollockPacking.", "PollockSquares.").replace(
            "PollockSquares.step", "PollockPacking.step")
    checks = {NS + ".main": "reduction " + NS + ".main " + earlier.NS + ".H3 "
              + " ".join(NS + ".H" + n for n in ("1", "2", "3"))}
    targets = [("step1", NS + ".H1"), ("step2", NS + ".H2")]
    if full:
        targets += [("cells", NS + ".H3"), ("packed", earlier.NS + ".H3"),
                    ("lift", earlier.earlier.NS + ".H3"),
                    ("uniform", earlier.earlier.earlier.NS + ".H4"),
                    ("residual", earlier.earlier.earlier.PARENT + ".H4"),
                    ("cover", "OMA." + base.module_name(base.R2).split(".")[1] + ".H3"),
                    ("first", "@OMA.S_oeis_a282349.main"), ("second", "@OMA.S_oeis_a131280.main")]
    for short, target in targets:
        name = "PollockSquares." + short
        checks[name] = "proof " + name + " " + target
    extras = ["PollockSquares.from_cells"]
    if full:
        extras += ["Octahedral.Grid.Squares.allSquares", "PollockBlocks.disjoint_cells"]
    text += "\n" + "".join("#print axioms _root_." + name + "\n" for name in extras)
    positions = {}
    for name, cmd in checks.items():
        text += "\n#oma_guard " + cmd + "\n"
        positions[name] = text.count("\n")
        text += "#print axioms _root_." + name + "\n"
    return text.encode(), positions, extras


def verify(tool, env, out, program, positions, extras):
    messages = base.compile_module(tool, env, out, "SquareAudit", program, keep_object=False)
    for name, line in positions.items():
        hits = [m for m in messages if m.get("fileName") == "SquareAudit.lean"
                and m.get("pos") == {"line": line, "column": 0}
                and m.get("severity") == "information" and m.get("data") == "OMA guard: ok"]
        base.require(len(hits) == 1, "Missing guard for " + name)
    base.audit(messages, [*positions, *extras])
    print(f"PASS {len(positions)} statement guards and {len(positions)+len(extras)} axiom reports")


def compile_squares(tool, env, out, data, local, prelude, index):
    rows = squares.measure(data)
    base.require(base.digest(squares.table_bytes(rows)) == index["table"], "Leaf budgets differ")
    print("PASS 15104 checked tile inventories, leaf bound 230957", flush=True)
    base.compile_module(tool, env, out, "SquareBudget", local["SquareBudget.lean"].encode())
    for k in range(118):
        source = squares.batch(rows, k)
        base.require(base.digest(source) == index["batches"][k], f"Different source for batch {k}")
        base.compile_module(tool, env, out, f"SquareBatch{k:03d}", source)
    all_text = squares.all_batches(rows)
    base.require(base.digest(all_text) == index["aggregate"], "Unexpected batch assembly")
    base.compile_module(tool, env, out, "SquareAll", all_text)
    base.compile_module(tool, env, out, "SquareGeometry", local["SquareGeometry.lean"].encode())
    base.compile_module(tool, env, out, "SquarePrelude", prelude.encode())
    base.compile_module(tool, env, out, "SquareLift", local["SquareLift.lean"].encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--fetch", action="store_true")
    g.add_argument("--oma", type=Path)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--sources-only", action="store_true")
    g.add_argument("--steps-only", action="store_true")
    g.add_argument("--full", action="store_true")
    p.add_argument("--mathlib", type=Path, default=base.BASE.LEAN / ".lake/packages/mathlib")
    p.add_argument("--packages", type=Path)
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--tmp", type=Path)
    p.add_argument("--proof-cache", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--cc")
    args = p.parse_args()
    if not __debug__ or args.jobs < 1:
        p.error("Use a positive worker count and keep Python assertions enabled")
    src, assembly, chain, local, full, prelude, index = inputs(args)
    base.require(len(index["batches"]) == 118, "Missing square batches")
    modes = {}
    for real, key in [(False, "steps"), (True, "full")]:
        program, positions, extras = audit_program(src, local, full, real)
        base.require(base.digest(program) == index[key], "Different final program " + key)
        modes[real] = (program, positions, extras)
    print("PASS both square audit programs", flush=True)
    if args.sources_only:
        return
    tool, libs = base.BASE.dependencies(args)
    with tempfile.TemporaryDirectory(prefix="pollock-sq-", dir=args.tmp) as name:
        out = Path(name).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"], LEAN_SYSROOT=str(tool.parent),
                   LEAN_NUM_THREADS="1", MIMALLOC_PURGE_DELAY="0", MIMALLOC_EAGER_COMMIT="0",
                   MIMALLOC_ARENA_EAGER_COMMIT="0", TEMP=str(out), TMP=str(out), TMPDIR=str(out))
        if args.full:
            base.compile_chain(src, assembly, tool, env, out, True)
        else:
            for ident in base.MODULES:
                statement = "." not in ident
                path = ("statements/" if statement else "reductions/") + ident + ".lean"
                base.compile_module(tool, env, out, base.module_name(ident), src[path].encode(), statement)
        for module, source in chain:
            base.compile_module(tool, env, out, module, source.encode())
        if args.full:
            obj = base.build_grid(args, tool, env, out)
            env["LEAN_PATH"] = str(obj) + os.pathsep + env["LEAN_PATH"]
            compile_squares(tool, env, out, obj.parent / "data", local, prelude, index)
        verify(tool, env, out, *modes[args.full])
    if args.full:
        print("PASS square partition, Pollock cover and both catalogue statements")
    else:
        print("PASS square reduction and two steps. The finite square certificate requires --full.")


if __name__ == "__main__":
    main()
