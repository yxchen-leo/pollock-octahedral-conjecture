"""Check the paper labels and references to audited Lean declarations.

Run --write to regenerate docs/theorem-map.md after reviewing changes.
This checks the index, not the mathematical translation of English prose.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
LEAN = ROOT / "lean"
INDEX = ROOT / "verification" / "paper-map.json"
OUTPUT = ROOT / "docs" / "theorem-map.md"
KINDS = {"thm": "Theorem", "lem": "Lemma", "prop": "Proposition",
         "cor": "Corollary", "exmp": "Example", "defn": "Definition"}
EVENT = re.compile(r"\\input\{([^}]+)\}|\\section\{|\\label\{([^}]+)\}")
DECL = re.compile(r"^(?:noncomputable )?(theorem|def|lemma|structure|inductive|abbrev) ([^\s:({]+)", re.M)


def require(test, why):
    if not test:
        raise ValueError(why)


def tex_locations():
    sites, files = {}, set()
    section = [0, 0, 0]
    tables = []

    def visit(path):
        require(path not in files and path.resolve().is_relative_to(PAPER), f"repeated TeX input {path}")
        files.add(path)
        source = path.read_text("utf8")
        for hit in EVENT.finditer(source):
            child, label = hit.groups()
            if child:
                visit(PAPER / (child.removesuffix(".tex") + ".tex"))
            elif label is None:
                section[:] = [section[0] + 1, 0, 0]
            else:
                require(label not in sites, "duplicate label " + label)
                if label.startswith("sec:") or label.startswith("sub:"):
                    sites[label] = None
                    continue
                kind = re.search(r"\\begin\{(thm|lem|prop|cor|exmp|defn)\}(?:\[[^\n]*\])?\s*$",
                                 source[:hit.start()])
                name = label
                if kind:
                    section[1] += 1
                    name = f"{KINDS[kind[1]]} {section[0]}.{section[1]}"
                    category = "statements"
                else:
                    require(label.startswith(("eq:", "tab:")), "unknown label " + label)
                    if label.startswith("eq:"):
                        category = "equations"
                        section[2] += 1
                        name = f"Equation ({section[0]}.{section[2]})"
                    else:
                        category = "tables"
                        tables.append(label)
                        name = f"Table {len(tables)}"
                loc = path.relative_to(ROOT).as_posix() + "#L" + str(source.count("\n", 0, hit.start())+1)
                sites[label] = (name, loc, category)
        for k in KINDS:
            require(source.count(r"\begin{" + k + "}") ==
                    len(re.findall(r"\\begin\{" + k + r"\}(?:\[[^\n]*\])?\s*\\label\{", source)),
                    f"missing label on {k} in {path}")

    visit(PAPER / "main.tex")
    require(files == set(PAPER.rglob("*.tex")), "unreferenced TeX files")
    for path in files:
        for label in re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", path.read_text("utf8")):
            require(label in sites, f"unresolved reference {label}")
    return {k:v for k,v in sites.items() if v}


def lean_locations():
    audit = set()
    for rel in ["Audit.lean", "Extension/ExtensionAudit.lean", "Extension/CompleteAudit.lean"]:
        audit.update(re.findall(r"^#print axioms (\S+)", (LEAN / rel).read_text("utf8"), re.M))
    items = {}
    files = [*LEAN.glob("*.lean"), *(LEAN/"Extension").glob("*.lean")]
    for path in files:
        if path.stem in {"Challenge", "CompleteSpec"}:
            continue
        source = path.read_text("utf8")
        ns = re.findall(r"^namespace (\S+)", source, re.M)
        if not ns:
            continue
        require(len(ns) == 1, f"review namespaces in {path}")
        for m in DECL.finditer(source):
            full = ns[0] + "." + m[2]
            require(full not in items, f"duplicate {full}")
            loc = path.relative_to(ROOT).as_posix() + "#L" + str(source.count("\n", 0, m.start())+1)
            items[full] = (m[1], loc)
    return items, audit


def alignment_checks(meta):
    file = ROOT / "scripts/PaperAlignment.lean"
    body = file.read_text("utf8")
    markers = list(re.finditer(r"^-- ([\w:]+)\ntheorem (\w+)\b", body, re.M))
    labels = [m[1] for m in markers]
    names = ["Octahedral.PaperAlignment." + m[2] for m in markers]
    require(labels == [r[0] for r in meta["statements"]], "wrong order or absent Lean alignment check")
    require(len(set(names)) == len(names) and
            names == re.findall(r"^#print axioms (\S+)", body, re.M), "alignment audit list differs")
    return {m[1]: "[Lean check](../scripts/PaperAlignment.lean#L" +
            str(body.count("\n", 0, m.start())+2) + ")" for m in markers}


def generate():
    meta = json.loads(INDEX.read_bytes())
    alignment = alignment_checks(meta)
    sites, (items, audit) = tex_locations(), lean_locations()
    seen, primary = set(), set()
    review = (ROOT / "docs/proof-audit.md").read_text("utf8")
    review_rows = [line.split("|")[1:-1] for line in review.splitlines()
                   if re.match(r"^\| (?:Theorem|Lemma|Proposition|Definition|Corollary|Example) ", line)]
    require([row[0].strip() for row in review_rows] ==
            [sites[item[0]][0] for item in meta["statements"]], "proof audit order or coverage")
    require(all(len(row) == 7 and all(x.strip() for x in row) and
                row[4].strip() in {"covered", "partial", "missing", "conflicting", "unclear"}
                for row in review_rows), "malformed audit rows")

    def link(short):
        if "/" in short:
            path = ROOT / short
            require(path.is_file() and path.resolve().is_relative_to(ROOT), f"missing {short}")
            return f"[{path.name}](../{short})"
        full = "Octahedral." + short
        require(full in items, f"unknown Lean reference {full}")
        kind, loc = items[full]
        if kind in {"theorem", "lemma"}:
            require(full in audit, f"missing axiom audit for {full}")
        return f"[`{short}`](../{loc})"

    rows = [
        "# From the manuscript to Lean",
        "",
        "Each numbered result, definition and example has a distinct primary declaration. "
        "Lean names below omit the prefix `Octahedral.`. "
        "Follow the first link in a row for the paper and the next for its formal counterpart. "
        "Supporting links identify additional steps, including where a hypothesis is proved. "
        "The [proof audit](proof-audit.md) records quantifiers, edge cases and the scope of each check.",
        "",
        "Each of the 17 **Lean check** links leads to a second mathematical transcription in "
        "[PaperAlignment.lean](../scripts/PaperAlignment.lean). The main theorem and the finite cover "
        "are compared with the separate final specifications. The full run checks these against the "
        "compiled proofs. The other entries check statements or definitions directly.",
        "",
        "The [index check](../scripts/check_paper_map.py) checks the labels, links and presence of "
        "proofs in the axiom audit lists. The explanation of what the formulas mean is a mathematical "
        "comparison. The [separate type checks](lean-bridge.md) compare Lean expressions. "
        "No program checks the meaning of English sentences.",
    ]
    for category, heading in [("statements","Numbered statements"), ("equations","Labelled formulas"),
                              ("tables","Numerical tables")]:
        rows.extend(["", "## " + heading, "",
                     "| Paper | Principal declaration | Interpretation and supporting checks |",
                     "| --- | --- | --- |"])
        for label, note, first, extra in meta[category]:
            require(label in sites and label not in seen, "unknown or repeated index row " + label)
            seen.add(label)
            name, site, cat = sites[label]
            require(cat == category and "|" not in note, "row format for " + label)
            if cat == "statements":
                require(first and first not in primary, "non-unique principal declaration " + label)
                primary.add(first)
                kind = items["Octahedral."+first][0]
                require(kind == ("def" if name.startswith("Definition") else "theorem"),
                        "wrong kind of declaration for " + label)
            a = link(first) if first else "External record"
            b = " · ".join(([alignment[label]] if label in alignment else []) + list(map(link, extra)))
            tex = "" if cat == "statements" else f" `{label}`"
            rows.append(f"| [{name}](../{site}){tex} | {a} | {note} {b} |")
    require(seen == sites.keys(), f"unmapped statements {sites.keys()-seen}")
    rows.extend(["", "## Interpreting coverage",
                 "",
                 "The direct traversal is a mathematical tree with a removal test at its leaves. "
                 "The second traversal uses a grouped digit formula. The Lean proof of the finite cover "
                 "uses a third way to organize the arithmetic, with three lifted roots and checked tile proofs. "
                 "It requires no assumption that any C or Python program is correct.",
                 "",
                 "See the [formalization guide](lean-bridge.md) and the [reproduction instructions](reproduction.md).", ""])
    return "\n".join(rows), [len(meta[x]) for x in ("statements", "equations", "tables")]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rendered, counts = generate()
    if args.write:
        OUTPUT.write_text(rendered, encoding="utf8", newline="\n")
    require(OUTPUT.read_text("utf8") == rendered, "outdated docs/theorem-map.md")
    print(f"PASS {counts[0]} numbered statements, {counts[1]} formulas, {counts[2]} tables")
