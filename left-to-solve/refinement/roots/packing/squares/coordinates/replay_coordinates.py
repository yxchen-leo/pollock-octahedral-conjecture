"""Check the bounded-coordinate criterion and its link to the Pollock cover."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
import replay_squares as parent

base = parent.base
R8 = parent.R7 + ".H3.R1"
MODULE = base.module_name(R8)
NS = "OMA." + MODULE.split(".")[1]
REDUCTION = "reductions/" + R8 + ".lean"
PROOF = "proofs/" + R8 + ".H1.lean"


def inputs(args):
    index = json.loads((HERE / "inputs.json").read_bytes())
    base.require(set(index["files"]) == {REDUCTION, PROOF}, "Unexpected local files")
    base.require(set(index["parent"]) == {"inputs.json", "replay_squares.py"}, "Unexpected parent")
    for folder, files in [(HERE, index["files"]), (HERE.parent, index["parent"])]:
        for name, digest in files.items():
            raw = base.as_lf((folder / name).read_bytes())
            base.require(base.digest(raw) == digest, "Hash mismatch in " + name)
    src, assembly, chain, local, full, prelude, reference = parent.inputs(args)
    reduction = base.as_lf((HERE / REDUCTION).read_bytes()).decode()
    proof = base.as_lf((HERE / PROOF).read_bytes()).decode()
    base.require(reduction.startswith("import " + parent.MODULE + "\n"), "Reduction parent changed")
    base.require(proof.startswith("import " + MODULE + "\n"), "Proof import changed")
    chain += [(MODULE, reduction), ("CoordinatesProof", proof)]
    return src, assembly, chain, local, full, prelude, reference, index


def audit_program(src, local, previous, full, reference):
    raw, old_checks, old_extras = parent.audit_program(src, local, previous, full)
    key = "full" if full else "steps"
    base.require(base.digest(raw) == reference[key], "Square program mismatch")
    text = "import CoordinatesProof\n" + raw.decode()
    if full:
        old = (f"theorem PollockSquares.cells : {parent.NS}.H3 :=\n"
               "  PollockBlocks.disjoint_cells Octahedral.Grid.Squares.allSquares")
        new = (f"theorem PollockCoordinates.bounded : {NS}.H2 :=\n"
               f"  {NS}.shrink OMA.solution\n"
               "    (PollockBlocks.disjoint_cells Octahedral.Grid.Squares.allSquares)\n\n"
               f"theorem PollockSquares.cells : {parent.NS}.H3 :=\n"
               f"  {NS}.main OMA.solution PollockCoordinates.bounded")
        base.require(text.count(old) == 1, "Unexpected grid interface")
        text = text.replace(old, new)
    extra = [NS + ".shrink", "PollockBox.all_checked", "PollockBox.check_sound",
             "PollockBox.scaled_iff", "PollockBox.sharp_two", "PollockBox.sharp_three",
             "PollockBox.sharp_five"]
    text += "\n" + "".join("#print axioms _root_." + name + "\n" for name in extra)
    add = {NS + ".main": f"reduction {NS}.main {parent.NS}.H3 {NS}.H1 {NS}.H2",
           "OMA.solution": "proof OMA.solution " + NS + ".H1"}
    if full:
        add["PollockCoordinates.bounded"] = "proof PollockCoordinates.bounded " + NS + ".H2"
    for name, command in add.items():
        text += f"\n#oma_guard {command}\n#print axioms _root_.{name}\n"
    guards = {}
    for i, line in enumerate(text.splitlines(), 1):
        if line.startswith("#oma_guard "):
            name = line.split()[2]
            base.require(name not in guards, "Duplicate guard for " + name)
            guards[name] = i
    base.require(set(guards) == set(old_checks) | set(add), "Missing statement guard")
    return text.encode(), guards, old_extras + extra


def verify(tool, env, out, program, guards, extras):
    messages = base.compile_module(tool, env, out, "CoordinatesAudit", program, keep_object=False)
    for name, line in guards.items():
        ok = [m for m in messages if m.get("fileName") == "CoordinatesAudit.lean"
              and m.get("pos") == {"line": line, "column": 0}
              and m.get("severity") == "information" and m.get("data") == "OMA guard: ok"]
        base.require(len(ok) == 1, "Missing guard for " + name)
    for name in [*guards, *extras]:
        hits = [m for m in messages if m["data"].strip().startswith("'" + name + "' ")]
        base.require(len(hits) == 1, "Missing or ambiguous report for " + name)
        if hits[0]["data"].strip() == "'" + name + "' does not depend on any axioms":
            print("PASS", name, [])
        else:
            base.audit(hits, [name])
    print(f"PASS {len(guards)} statement guards and {len(guards)+len(extras)} axiom reports")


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
    src, assembly, chain, local, full, prelude, reference, index = inputs(args)
    base.require(len(reference["batches"]) == 118, "Missing square batches")
    modes = {}
    for real, key in [(False, "steps"), (True, "full")]:
        program, guards, extras = audit_program(src, local, full, real, reference)
        base.require(base.digest(program) == index[key], "Different final program " + key)
        modes[real] = (program, guards, extras)
    print("PASS both coordinate audit programs", flush=True)
    if args.sources_only:
        return
    tool, libs = base.BASE.dependencies(args)
    with tempfile.TemporaryDirectory(prefix="pollock-coord-", dir=args.tmp) as name:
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
            parent.compile_squares(tool, env, out, obj.parent / "data", local, prelude, reference)
        verify(tool, env, out, *modes[args.full])
    if args.full:
        print("PASS bounded coordinates, the square cover and both catalogue statements")
    else:
        print("PASS coordinate bounds, sharp examples and reductions. Use --full for the grid.")


if __name__ == "__main__":
    main()
