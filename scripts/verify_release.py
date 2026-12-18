"""Check published file hashes, Lean source inventory and basic PDF integrity."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re

from check_lean import ROOT, source_check


def main():
    recorded = set()
    for line in (ROOT / "verification/SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, path = line.split("  ", 1)
        rel = PurePosixPath(path)
        if rel.is_absolute() or ".." in rel.parts or path in recorded:
            raise SystemExit("Unexpected path " + path)
        f = ROOT / rel
        if not f.resolve().is_relative_to(ROOT) or f.is_symlink() or not f.is_file():
            raise SystemExit("Missing or unsafe file " + path)
        if hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            raise SystemExit("Digest mismatch " + path)
        recorded.add(path)
    meta = json.loads((ROOT / "verification/manifest.json").read_bytes())
    pdf = (ROOT / meta["paper"]).read_bytes()
    if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
        raise SystemExit("PDF envelope invalid")
    if not {"README.md", "CITATION.cff", "lean/Solution.lean", "lean/Audit.lean",
            "paper/main.tex", "verification/manifest.json", meta["paper"]} <= recorded:
        raise SystemExit("Incomplete release list")
    for p in (ROOT / "paper").rglob("*.tex"):
        if p.relative_to(ROOT).as_posix() not in recorded:
            raise SystemExit("Unlisted TeX file " + p.name)
        for ref in re.findall(r"\\input\{([^}]+)\}", p.read_text(encoding="utf-8")):
            if "paper/" + ref.removesuffix(".tex") + ".tex" not in recorded:
                raise SystemExit("Missing TeX input " + ref)
    source_check()
    config = json.loads((ROOT / "lean/replay.json").read_bytes())
    if len(config["modules"]) != meta["local_modules"]:
        raise SystemExit("Module count mismatch")
    spec = json.loads((ROOT / "lean/comparator.json").read_bytes())
    if config["audit"] != meta["axiom_lists"] or spec["theorem_names"] != meta["type_matches"]:
        raise SystemExit("Audit coverage differs")
    if hashlib.sha256(pdf).hexdigest() != meta["paper_sha256"]:
        raise SystemExit("Manuscript digest differs")
    print("PASS", len(recorded), "SHA-256 digests, PDF envelope, TeX inputs and Lean sources")


if __name__ == "__main__":
    main()
