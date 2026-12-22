"""Validate the recorded checks, paper index and sources without launching Lean.

Use lean/Extension/check.py --full to execute the proof replay.
"""
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys
import tempfile

from check_lean import CONFIG, ROOT, SPEC, require
import check_gram
import check_regularity
import check_paper_map as paper

sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "lean/Extension"))
sys.path.insert(0, str(ROOT / "lean/Extension/grid"))
sys.path.insert(0, str(ROOT / "computations/independent"))
import check as core
import proof_records
import fresh_batches
import run_independent

RECORDS = ROOT / "verification"
LOGS = ["lean-core.log", "lean-axioms.log", "lean-final.log", "lean-counts.log", "lean-paths.log",
        "lean-polynomial.log"]


def hashes():
    recorded = set()
    for line in (RECORDS / "SHA256SUMS").read_text("utf8").splitlines():
        digest, path = line.split("  ", 1)
        rel = PurePosixPath(path)
        require(rel.as_posix() == path and not rel.is_absolute() and ".." not in rel.parts
                and "\\" not in path and path not in recorded, "Unexpected path " + path)
        f = ROOT / rel
        require(f.resolve().is_relative_to(ROOT) and not f.is_symlink() and f.is_file(),
                "Missing or unsafe file " + path)
        require(hashlib.sha256(f.read_bytes()).hexdigest() == digest, "Digest mismatch " + path)
        recorded.add(path)
    required = {"README.md", "CITATION.cff", "formalization.yaml", "NOTICE", "LICENSE",
                "lean/Solution.lean", "lean/Audit.lean", "lean/Challenge.lean", "lean/replay.json",
                "lean/comparator.json", "paper/main.tex", "verification/manifest.json",
                "verification/grid-checks.tsv", "verification/grid-sources.sha256",
                "verification/grid-fresh.tsv",
                "verification/paper-map.json", "verification/paper.log", "verification/lean.log",
                ".github/workflows/verify.yml", "output/pdf/PollockOctahedral.pdf"}
    required.update("verification/" + name for name in LOGS)
    for folder in ("paper", "scripts", "computations", "lean/Extension", "docs", "verification"):
        for file in (ROOT / folder).rglob("*"):
            if file.is_file() and file.suffix in {
                ".lean", ".py", ".c", ".h", ".md", ".tex", ".json", ".log", ".tsv", ".txt", ".sha256"
            }:
                required.add(file.relative_to(ROOT).as_posix())
    required.update(f"lean/{m}.lean" for m in CONFIG["modules"])
    require(required <= recorded, f"Unlisted files {sorted(required-recorded)}")
    return recorded


def ordered(log, prefix, expected):
    lines = [s[len(prefix):] for s in log.splitlines() if s.startswith(prefix)]
    require(lines == list(expected), "Coverage differs for " + prefix)


def walk(log, roots, modules):
    parts = log.split("WALK " + roots + "\n")
    require(len(parts) == 2, "Missing or repeated walk for " + roots)
    block = re.split(r"^(?:WALK |PASS )", parts[1], flags=re.M)[0]
    names = [n.replace("/", ".") for n in modules]
    cnt, thms = core.check_walk(block, names)
    return {"modules": len(names), "declarations": cnt, "theorems": thms,
            "closure": int(re.search(r"^CLOSURE \d+ (\d+)", block, re.M)[1])}


def proof_summary():
    names = core.sources()
    results = core.final_names()
    alignment = core.paper_names()
    first, audit, last, counts, paths, polynomial = [(RECORDS / file).read_text("utf8") for file in LOGS]
    require(all(not re.search(r"(?:^|\s)(?:error|warning):|Traceback", s, re.M)
                for s in (first, audit, last, counts, paths, polynomial)), "Diagnostic in verification log")
    compiled = CONFIG["modules"] + core.EXTRA + ["CompleteSpec", "PaperAlignment"]
    ordered(first, "COMPILE ", compiled)
    ordered(first, "MATCH ", SPEC["theorem_names"])
    ordered(first, "replaying ", ["PaperAlignment", "Challenge", "CompleteSpec"])
    ordered(first, "WALK ", ["ExtensionAudit,PaperAlignment", "Challenge"])
    ordered(first, "EXTENSION AXIOM CHECKS ", [str(len(names)), str(len(alignment))])
    for line in (f"SOURCE INVENTORY {len(core.EXTRA)} core modules and {len(results)-1} final results",
                 "REPLAY leanchecker -v --fresh ExtensionAudit",
                 "PASS core proof replay up to the tile obligation", "replaying PaperAlignment",
                 f"PASS paper alignment {len(alignment)}", "PASS core dependencies", "PASS specification replays"):
        require(first.splitlines().count(line) == 1, "Missing core check " + line)
    require(f"Lean (version {CONFIG['lean']}," in first and "Mathlib " + CONFIG["mathlib"] in first,
            "Lean or Mathlib version mismatch")
    legacy = (RECORDS / "lean.log").read_text("utf8")
    rows = [s for s in first.splitlines() if s.startswith("AXIOMS ")]
    require(rows == [s for s in legacy.splitlines() if s.startswith("AXIOMS ")],
            "Original axiom results changed")
    require([s.split()[1] for s in rows] == CONFIG["audit"] and
            all(set(s.split()[2:]) <= set(CONFIG["permitted_axioms"]) for s in rows),
            "Invalid original axiom reports")
    core.extra_audit(audit, names)
    core.extra_audit(first, alignment)
    core.extra_audit(last, results)
    poly_names = core.polynomial_names()
    core.extra_audit(polynomial, poly_names)
    ordered(polynomial, "COMPILE ", ["PolynomialStatement", "PolynomialCheck"])
    ordered(polynomial, "replaying ", ["PolynomialStatement with --fresh", "PolynomialCheck"])
    ordered(polynomial, "WALK ", ["PolynomialCheck"])
    ordered(polynomial, "EXTENSION AXIOM CHECKS ", [str(len(poly_names))])
    require(polynomial.rstrip().endswith("PASS division-free statement, sharp bounds and exception list"),
            "Missing polynomial statement result")
    arithmetic = check_gram.arithmetic_names()
    core.extra_audit(counts, arithmetic)
    ordered(counts, "COMPILE ", ["PaperCounts"])
    ordered(counts, "EXTENSION AXIOM CHECKS ", [str(len(arithmetic))])
    ordered(counts, "REPLAY ", ["leanchecker -v --fresh PaperCounts"])
    ordered(counts, "WALK ", ["PaperCounts"])
    require(f"Lean (version {CONFIG['lean']}," in counts and
            counts.rstrip().endswith("PASS Table 4 domains and cardinalities"),
            "Missing Table 4 checks")
    ordered(last, "COMPILE ", ["Complete", "CompleteAudit"])
    ordered(last, "MATCH ", results[1:])
    ordered(last, "replaying ", ["Complete", "CompleteAudit"])
    ordered(last, "WALK ", ["CompleteAudit"])
    ordered(last, "EXTENSION AXIOM CHECKS ", [str(len(results))])
    require(last.rstrip().endswith("PASS complete proof with both inputs discharged"),
            "Missing final result")
    grid = proof_records.verify(proof_records.INDEX.read_text("ascii"))
    grid["fresh_batches"] = fresh_batches.verify(proof_records.INDEX.read_bytes(),
                                                 fresh_batches.INDEX.read_bytes())
    require(grid["fresh_batches"] == grid["batches"], "Incomplete batch replay")
    trace = paths.splitlines()
    require(trace[0] == "PASS fresh core objects and grid import identity" and
            trace[-1] == "PASS proof paths " + str(grid["slices"]), "Missing proof path checks")
    total = core.check_paths("\n".join(trace[1:-1]), proof_records.INDEX.read_text("ascii"))
    require(total == grid["slices"], "Proof paths and record counts differ")
    grid_names = (["GridCertificate", "Complete", "CompleteAudit"] +
                  [f"GridPiece{i:04d}" for i in range(grid["pieces"])] +
                  [f"GridBatch{i:03d}" for i in range(grid["batches"])])
    walks = {
        "core": walk(first, "ExtensionAudit,PaperAlignment", [m for m in compiled if m != "Challenge"]),
        "challenge": walk(first, "Challenge", ["Challenge"]),
        "counts": walk(counts, "PaperCounts", ["PaperCounts"]),
        "final": walk(last, "CompleteAudit", grid_names),
        "polynomial": walk(polynomial, "PolynomialCheck", ["PolynomialStatement", "PolynomialCheck"]),
    }
    return {
        "additional_core_modules": len(core.EXTRA),
        "additional_axiom_checks": len(names),
        "alignment_checks": len(alignment),
        "polynomial_checks": poly_names,
        "count_checks": len(arithmetic),
        "reachable_grid_slices": total,
        "final_axiom_checks": results,
        "final_type_matches": results[1:],
        "grid": grid, "dependency_walks": walks,
        "permitted_axioms": CONFIG["permitted_axioms"],
    }


def independent_records():
    # Reconstruct the per-strip files, checking every digest, area and row total.
    directory = RECORDS / "independent"
    data = json.loads((directory / "verified.json").read_bytes())
    src = ROOT / "computations/independent"
    digests = {n: run_independent.sha(src / n)
               for n in ("independent.py", "run_independent.py", "verify_independent.c")}
    blocks = re.split(rb"(?m)(?=^row )", (directory / "strips.txt").read_bytes())
    require(blocks.pop(0) == b"" and len(blocks) == len(run_independent.ROWS), "Bad strip count")
    with tempfile.TemporaryDirectory(prefix="pollock-records-") as work:
        folder = Path(work)
        (folder / "logs").mkdir()
        for i, block in zip(sorted(run_independent.ROWS), blocks):
            (folder / f"logs/{i}.txt").write_bytes(block)
        checked = run_independent.summarize(folder, {"selection": data["construction"],
                                                      "source_digests": digests})
        require(checked == data, "Strip records differ")
    return {k: data[k] for k in ("rows", "area_per_class", "tests", "passed", "stops", "unresolved")}


def manuscript(meta):
    require(meta["paper"] == "output/pdf/PollockOctahedral.pdf", "Unexpected PDF path")
    pdf = (ROOT / meta["paper"]).read_bytes()
    require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "Invalid PDF envelope")
    digest = hashlib.sha256(pdf).hexdigest()
    require(digest == meta["paper_sha256"] and digest in (RECORDS / "paper.log").read_text("utf8"),
            "Manuscript digest differs")
    require(len(list((ROOT / "paper").rglob("*.tex"))) == meta["tex_files"], "TeX count differs")
    rendered, counts = paper.generate()
    require(paper.OUTPUT.read_text("utf8") == rendered, "Stale statement index")
    require(counts == [17, 33, 4], "Check statement, formula and table counts")
    audit = (ROOT / "docs/proof-audit.md").read_text("utf8").splitlines()
    rows = [line.split("|")[1:-1] for line in audit
            if re.match(r"^\| (?:Theorem|Lemma|Proposition|Definition|Corollary|Example) ", line)]
    require(len(rows) == counts[0] and all(row[4].strip() == "covered" for row in rows),
            "Open or unreported paper obligations")
    check_gram.main()
    check_regularity.check()


def main():
    if not __debug__:
        raise SystemExit("Run without -O for all arithmetic checks")
    recorded = hashes()
    meta = json.loads((RECORDS / "manifest.json").read_bytes())
    manuscript(meta)
    original = meta["baseline"]
    require(len(CONFIG["modules"]) == original["local_modules"] and
            CONFIG["audit"] == original["axiom_lists"] and
            SPEC["theorem_names"] == original["type_matches"], "Original audit coverage differs")
    require(meta["lean"] == CONFIG["lean"] and meta["mathlib"] == CONFIG["mathlib"], "Pin mismatch")
    require(proof_summary() == meta["proof"] and meta["formal_inputs"] == [],
            "Proof summary or inputs differ")
    require(independent_records() == meta["independent_cover"], "Strip totals differ")
    print("PASS", len(recorded), "SHA-256 digests, manuscript, source inventory and verification records")


if __name__ == "__main__":
    main()
