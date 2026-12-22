"""Check the Pollock reduction by counting disjoint ternary residue classes."""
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
import replay_roots as earlier

base = earlier.base
R6 = earlier.R5 + ".H3.R1"
MODULE = base.module_name(R6)
NS = "OMA." + MODULE.split(".")[1]


def material(args):
    src, assembly, fixed, parent, _, previous = earlier.material(args)
    index = json.loads((HERE / "inputs.json").read_bytes())
    expected = {"Packing.lean", "reductions/" + R6 + ".lean"}
    expected.update("proofs/" + R6 + ".H" + n + ".lean" for n in ("1", "2"))
    base.require(set(index["files"]) == expected, "Unexpected source list")
    local = {}
    for path, digest in index["files"].items():
        raw = base.as_lf((HERE / path).read_bytes())
        base.require(base.digest(raw) == digest, "Hash mismatch in " + path)
        local[path] = raw.decode()
    group = ""
    for n, name in [("1", "step1"), ("2", "step2")]:
        text = local["proofs/" + R6 + ".H" + n + ".lean"]
        head, body = text.split("\n", 1)
        base.require(head == "import " + MODULE and body.count("theorem OMA.solution") == 1,
                     "Unexpected proof " + n)
        group += "\n" + body.replace("theorem OMA.solution", "theorem PollockPacking." + name) + "\n"
    full = local["Packing.lean"]
    opening = "import " + earlier.MODULE + "\n"
    previous_group = previous.split(opening, 1)[1].split("theorem PollockRoot.uniform", 1)[0]
    previous_group = previous_group.replace("theorem PollockRoot.lift", "theorem PollockPacking.byTiles")
    base.require(full.count(previous_group) == full.count(group) == 1, "Different step bodies")
    base.require(base.digest(full.encode()) == index["assembled_sha256"], "Packing assembly differs")
    # The converse needs the first two lemmas and the previous proposition as input.
    # Its proof uses no imported grid. Check it also in --steps-only mode.
    opening = "namespace " + NS + "\n"
    closing = "end " + NS + "\n"
    base.require(full.count(opening) == full.count(closing) == 1, "Unexpected namespace")
    start = full.index(opening)
    end = full.index(closing, start) + len(closing)
    converse = full[start:end]
    base.require(converse.count("theorem reconstruct :") == 1, "Missing converse")
    group += "\n" + converse
    print("PASS packing assembly", index["assembled_sha256"], flush=True)
    return src, assembly, fixed, parent, local["reductions/" + R6 + ".lean"], group, full


def verify(src, group, full, tool, env, out):
    checks = {NS + ".main": "reduction " + NS + ".main " + earlier.NS + ".H3 "
              + " ".join(NS + ".H" + n for n in ("1", "2", "3"))}
    for n, name in [("1", "step1"), ("2", "step2")]:
        name = "PollockPacking." + name
        checks[name] = "proof " + name + " " + NS + ".H" + n
    if full:
        for name, prop in [("byTiles", earlier.NS + ".H3"), ("packed", NS + ".H3"),
                           ("lift", earlier.NS + ".H3"), ("uniform", earlier.earlier.NS + ".H4"),
                           ("residual", earlier.earlier.PARENT + ".H4"),
                           ("cover", "OMA." + base.module_name(base.R2).split(".")[1] + ".H3"),
                           ("first", "@OMA.S_oeis_a282349.main"),
                           ("second", "@OMA.S_oeis_a131280.main")]:
            name = "PollockPacking." + name
            checks[name] = "proof " + name + " " + prop
        program = full
    else:
        program = "import " + MODULE + "\n" + group
    marker = "import " + MODULE + "\n"
    base.require(program.count(marker) == 1, "Unexpected reduction import")
    pos = program.index(marker) + len(marker)
    guard = src["tools/oma_guard.lean"].removeprefix("import Lean\n")
    text = program[:pos] + guard + "\n" + program[pos:]
    proof = "PollockPacking.step1 PollockPacking.step2"
    text += (f"\ntheorem PollockPacking.equivalence : {earlier.NS}.H3 ↔ {NS}.H3 :=\n"
             f"  ⟨{NS}.reconstruct {proof}, {NS}.main {proof}⟩\n"
             "#print axioms _root_.PollockPacking.equivalence\n")
    positions = []
    for name, cmd in checks.items():
        text += "\n#oma_guard " + cmd + "\n"
        positions.append(text.count("\n"))
        text += "#print axioms _root_." + name + "\n"
    messages = base.compile_module(tool, env, out, "LtsPacking", text.encode(), keep_object=False)
    for name, line in zip(checks, positions):
        hits = [m for m in messages if m.get("fileName") == "LtsPacking.lean"
                and m.get("pos") == {"line": line, "column": 0}
                and m.get("severity") == "information" and m.get("data") == "OMA guard: ok"]
        base.require(len(hits) == 1, "Missing guard for " + name)
    base.audit(messages, [*checks, "PollockPacking.equivalence"])
    if full:
        print("PASS disjoint classes, the three-root step, H3 and both catalogue statements")
    else:
        print("PASS reduction and two steps, including the equivalence. The grid still requires --full.")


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
    src, assembly, fixed, parent, reduction, group, full = material(args)
    if args.sources_only:
        return
    tool, libs = base.BASE.dependencies(args)
    with tempfile.TemporaryDirectory(prefix="pollock-packing-", dir=args.tmp) as name:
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
        base.compile_module(tool, env, out, earlier.earlier.MODULE, fixed.encode())
        base.compile_module(tool, env, out, earlier.MODULE, parent.encode())
        base.compile_module(tool, env, out, MODULE, reduction.encode())
        if args.full:
            obj = base.build_grid(args, tool, env, out)
            env["LEAN_PATH"] = str(obj) + os.pathsep + env["LEAN_PATH"]
        verify(src, group, full if args.full else None, tool, env, out)


if __name__ == "__main__":
    main()
