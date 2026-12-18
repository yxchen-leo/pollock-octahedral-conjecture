"""Build from Lean source in a temporary directory and replay the selected lemmas.

Requires Python >= 3.10 and the pinned Lean and Mathlib builds. The default
uses lean/.lake/packages populated by Lake. No repository files are written.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
CONFIG = json.loads((LEAN / "replay.json").read_bytes())
SPEC = json.loads((LEAN / "comparator.json").read_bytes())
EXE = ".exe" if os.name == "nt" else ""


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def execute(args, env=None):
    # A virus scanner or another reader can briefly lock an olean on Windows.
    for retry in range(6):
        r = subprocess.run(list(map(str, args)), cwd=LEAN, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        data = r.stdout.decode("utf-8", errors="replace")
        if r.returncode == 0:
            return data
        if os.name != "nt" or "failed to open file" not in data or ": 32" not in data:
            break
        time.sleep(1 + retry)
    raise SystemExit(f"{Path(args[0]).name} failed ({r.returncode})\n{data[-4500:]}")


def check_axioms(output):
    entries = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    expected = CONFIG["audit"]
    require([name for name, _ in entries] == expected, f"Different audit coverage\n{output}")
    allowed = set(CONFIG["permitted_axioms"])
    require(allowed == {"propext", "Quot.sound", "Classical.choice"}, "Axiom policy changed")
    for name, axioms in entries:
        actual = {s.strip() for s in axioms.split(",") if s.strip()}
        require(actual <= allowed, "Unexpected axioms on " + name + ": " + axioms)
        print(f"AXIOMS {name} {' '.join(sorted(actual))}", flush=True)


def source_check():
    require((LEAN / "lean-toolchain").read_text().strip() ==
            "leanprover/lean4:v" + CONFIG["lean"], "Toolchain mismatch")
    source = {p.stem for p in LEAN.glob("*.lean")}
    require(set(CONFIG["modules"]) == source, "Unexpected Lean source list")
    for m in CONFIG["modules"]:
        raw = (LEAN / (m + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(raw).hexdigest() == CONFIG["sha256_LF"][m],
                "Source digest mismatch for " + m)
        require(not re.search(rb"(?m)^\s*import\s+Challenge\b", raw), "Interface leakage")
        require(not re.search(rb"\b(?:axiom|sorry|admit|native_decide)\b", raw),
                "Unexpected dependency in " + m)
    require(CONFIG["modules"][-2:] == ["Audit", "Challenge"], "Missing audits")
    require(set(SPEC["theorem_names"]) <= set(CONFIG["audit"]), "Unexpected theorem name")
    require(SPEC["permitted_axioms"] == CONFIG["permitted_axioms"], "Axiom policy mismatch")


def dependencies(opts):
    tool = opts.lean_bin
    if tool is None:
        tool = Path(execute(["lean", "--print-prefix"]).strip()) / "bin"
    tool = tool.resolve()
    version = execute([tool / ("lean" + EXE), "--version"]).strip()
    require("version " + CONFIG["lean"] + "," in version, "Unexpected Lean: " + version)
    print(version, flush=True)
    math = opts.mathlib.resolve()
    packages = opts.packages.resolve() if opts.packages else math.parent
    manifest = json.loads((LEAN / "lake-manifest.json").read_bytes())
    installed = []
    for entry in manifest["packages"]:
        name = entry["name"]
        if name == "mathlib":
            require(entry["rev"] == CONFIG["mathlib"], "Manifest mismatch")
        path = math if name == "mathlib" else packages / name
        revision = execute(["git", "-C", path, "rev-parse", "HEAD"]).strip()
        require(revision == entry["rev"], "Wrong revision of " + name)
        lib = path / ".lake/build/lib/lean"
        if lib.is_dir():
            installed.append(lib)
    require(math / ".lake/build/lib/lean" in installed, "Build or cache Mathlib first")
    print("PINNED", len(manifest["packages"]), "Git revisions including Mathlib", CONFIG["mathlib"],
          flush=True)
    return tool, installed


def run(opts):
    source_check()
    if opts.sources_only:
        print("Source inventory OK", len(CONFIG["modules"]), "modules")
        return
    tool, libraries = dependencies(opts)
    lean = tool / ("lean" + EXE)
    with tempfile.TemporaryDirectory(prefix="study-", dir=opts.tmp) as d:
        dest = Path(d).resolve()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [dest, *libraries])),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"],
                   MIMALLOC_PURGE_DELAY="0", LEAN_SYSROOT=str(tool.parent))
        for m in CONFIG["modules"]:
            out = dest / (m + ".olean")
            print("COMPILE", m, flush=True)
            result = execute([lean, "-j1", "-DElab.async=false", "-R", LEAN, "-o", out,
                              LEAN / (m + ".lean")], env)
            require("warning:" not in result, f"Warning compiling {m}\n{result}")
            if opts.verbose and result:
                print(result.rstrip())
            if m == "Audit":
                check_axioms(result)
        types = execute([lean, "-j1", "--run", ROOT / "scripts/CheckTypes.lean",
                         *SPEC["theorem_names"]], env)
        require(types.splitlines() == ["MATCH " + n for n in SPEC["theorem_names"]],
                "Type comparison failed: " + types)
        print(types.rstrip(), flush=True)
        checker = tool / ("leanchecker" + EXE)
        print("REPLAY leanchecker -v --fresh Audit", flush=True)
        replay = execute([checker, "-v", "--fresh", "Audit"], env)
        require("replaying Audit with --fresh" in replay, "Missing kernel replay marker")
        print("PASS fresh replay including all listed lemmas and their dependency closure", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib", type=Path, default=LEAN / ".lake/packages/mathlib")
    cli.add_argument("--packages", type=Path, help="Directory of Mathlib's dependency checkouts")
    cli.add_argument("--lean-bin", type=Path, help="Directory containing lean and leanchecker")
    cli.add_argument("--tmp", type=Path, help="Existing temporary parent directory")
    cli.add_argument("--verbose", action="store_true")
    cli.add_argument("--sources-only", action="store_true", help="Check files only, without invoking Lean")
    run(cli.parse_args())
