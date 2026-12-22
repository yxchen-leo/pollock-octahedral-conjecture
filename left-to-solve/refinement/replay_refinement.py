"""Rebuild the Pollock proof via the reduced grid and its uniform substitutions."""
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
import replay as base

R4 = base.R3 + ".H4.R1"
MODULE = base.module_name(R4)
NS = "OMA." + MODULE.split(".")[1]
PARENT = "OMA." + base.module_name(base.R3).split(".")[1]


def material(args):
    src, pin = base.load_inputs(args)
    assembly = base.compose(src)
    base.require(base.digest(assembly) == pin["assembly_sha256"], "Upstream assembly differs")
    index = json.loads((HERE / "inputs.json").read_bytes())
    local = {}
    expected = {"Grid.lean", "reductions/" + R4 + ".lean"}
    expected.update("proofs/" + R4 + ".H" + str(n) + ".lean" for n in (1, 2, 3))
    base.require(set(index["files"]) == expected, "Unexpected file inventory")
    for path, digest in index["files"].items():
        raw = base.as_lf((HERE / path).read_bytes())
        base.require(base.digest(raw) == digest, "Hash mismatch in " + path)
        local[path] = raw.decode()
    group = ""
    for n in ("1", "2", "3"):
        text = local["proofs/" + R4 + ".H" + n + ".lean"]
        head, body = text.split("\n", 1)
        base.require(head == "import " + MODULE and body.count("theorem OMA.solution") == 1,
                     "Unexpected step " + n)
        group += "\n" + body.replace("theorem OMA.solution", "theorem PollockFixed.proof" + n) + "\n"
    full = local["Grid.lean"]
    base.require(full.count(group) == 1, "Grid proof does not contain the three exact step bodies")
    base.require(base.digest(full.encode()) == index["assembled_sha256"], "Grid assembly differs")
    print("PASS original inputs and refined grid assembly", index["assembled_sha256"], flush=True)
    return src, assembly, local["reductions/" + R4 + ".lean"], group, full


def verify(src, group, full, tool, env, out):
    checks = {NS + ".main": "reduction " + NS + ".main " + PARENT + ".H4 "
              + " ".join(NS + ".H" + str(n) for n in (1, 2, 3, 4))}
    for n in ("1", "2", "3"):
        name = "PollockFixed.proof" + n
        checks[name] = "proof " + name + " " + NS + ".H" + n
    if full:
        for name, prop in [("grid", NS + ".H4"), ("residual", PARENT + ".H4"),
                           ("cover", "OMA." + base.module_name(base.R2).split(".")[1] + ".H3"),
                           ("first", "@OMA.S_oeis_a282349.main"),
                           ("second", "@OMA.S_oeis_a131280.main")]:
            name = "PollockFixed." + name
            checks[name] = "proof " + name + " " + prop
        program = full
        pos = program.index("namespace PollockReverse")
    else:
        program = "import " + MODULE + "\n" + group
        pos = program.index("\n") + 1
    guard = src["tools/oma_guard.lean"].removeprefix("import Lean\n")
    text = program[:pos] + guard + "\n" + program[pos:]
    positions = []
    for name, cmd in checks.items():
        text += "\n#oma_guard " + cmd + "\n"
        positions.append(text.count("\n"))
        text += "#print axioms _root_." + name + "\n"
    messages = base.compile_module(tool, env, out, "LtsFixed", text.encode(), keep_object=False)
    for name, line in zip(checks, positions):
        hits = [m for m in messages if m.get("fileName") == "LtsFixed.lean"
                and m.get("pos") == {"line": line, "column": 0}
                and m.get("severity") == "information" and m.get("data") == "OMA guard: ok"]
        base.require(len(hits) == 1, "Missing guard for " + name)
    base.audit(messages, checks)
    if full:
        print("PASS uniform grid, residual, H3 and both catalogue statements")
    else:
        print("PASS reduction and three steps. The uniform grid still requires --full.")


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
    src, assembly, reduction, group, full = material(args)
    if args.sources_only:
        return
    tool, libs = base.BASE.dependencies(args)
    with tempfile.TemporaryDirectory(prefix="pollock-refined-", dir=args.tmp) as name:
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
        base.compile_module(tool, env, out, MODULE, reduction.encode())
        if args.full:
            obj = base.build_grid(args, tool, env, out)
            env["LEAN_PATH"] = str(obj) + os.pathsep + env["LEAN_PATH"]
        verify(src, group, full if args.full else None, tool, env, out)


if __name__ == "__main__":
    main()
