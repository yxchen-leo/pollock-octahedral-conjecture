"""Recompute the finite transfer tests and index the 102 regularity results.

The matrix test uses evaluations on six vectors and full residue cubes.
The Lean proof uses coefficient comparison and often a shorter period.
Run with --write to update docs/regularity.md after reviewing the results.
"""
import argparse
from collections import Counter
from itertools import product
import json
from math import lcm
import re

from check_interfaces import jones_pall
from check_paper_map import lean_locations, require, ROOT

EXT = ROOT / "lean/Extension"
INDEX = ROOT / "docs/regularity.md"
TRIPLE = r"\(\d+,\d+,\d+\)"
STEP = r"⟨\d+,\d+,\d+,\d+,\d+,\s*\(\("
VECTORS = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1))
RESTRICTED = {(1,4,36): (12,5), (1,1,16): (8,1), (1,2,32): (8,1), (1,8,64): (8,1)}


def data(text):
    return json.loads(text.translate(str.maketrans("()⟨⟩", "[][]")))


def triple(text):
    return tuple(data(text))


def form(f, x):
    return sum(a*b*b for a, b in zip(f, x))


def image(M, x):
    return tuple(sum(r[i]*x[i] for i in range(3)) for r in M)


def identity(F, G, M, a, b):
    require(len(M) == 3 and all(len(row) == 3 and all(type(x) is int for x in row)
                                for row in M), "Expected a three by three integer matrix")
    # A quadratic form is determined by the basis vectors and their pairwise sums.
    require(all(a*form(F, image(M, v)) == b*form(G, v) for v in VECTORS),
            f"Wrong quadratic identity for {F}, {G}, {M}")


def step(stats, f, g, record, unconditional):
    k, d, m, period, mask, forward, reverse = record
    require(all(type(z) is int and z > 0 for z in (k,d,m,period)) and
            type(mask) is int and mask >= 0 and period % d == period**2 % m == 2*period % m == 0,
            f"Bad divisibility data for {f} and {g}")
    identity(g, f, forward, 1, k)
    for M in reverse:
        identity(f, g, M, k, d*d)
    bound = lcm(d, m)
    require(bound <= 32, "Review enlarged residue domain")
    accepted = {v for v in range(m) if mask & (1 << v)}
    for x in product(range(bound), repeat=3):
        if unconditional:
            require(k*form(f, x) % m in accepted, f"Missed scaled residue of {f} at {x}")
        if form(g, x) % m in accepted:
            require(any(all(t % d == 0 for t in image(M, x)) for M in reverse),
                    f"No integral return from {g} at {x}")
            stats["marked"] += 1
    stats.update(steps=1, reverse=len(reverse), vectors=bound**3)
    return k, m, accepted


def simple(stats, text, table):
    parent = {}
    pattern = (rf"^theorem (\w+)[^\n]*? : Regular ({TRIPLE}) :=\s*"
               rf"(?:Transfer\.)?transfer \(g\s*:=\s*({TRIPLE})\) (⟨[^⟩]*⟩)")
    for name, F, G, spec in re.findall(pattern, text, re.M):
        f, g = triple(F), triple(G)
        require(f not in parent and name.endswith("_" + key(f)), "Unexpected row " + name)
        parent[f] = g
        record = data(spec)
        step(stats, f, g, record, True)
        if table:
            stats["base_reverse"] += len(record[-1])
    return parent


def plans(stats, text):
    plans_seen = set()
    for match in re.finditer(r"^def (bs_[0-9_]+) : List Branch :=\s*(\[.*?\])\n\ntheorem (.*?)(?:\n\n|\Z)",
                             text, re.S | re.M):
        name, raw, body = match.groups()
        f = tuple(map(int, name[3:].split("_")))
        header = re.search(r"(all_plan|plan) (\d+) (\d+) " + name + r"\b([^\n]*)", body)
        require(header and len(f) == 3 and f not in plans_seen, "Bad plan " + name)
        require("(" + ",".join(map(str, f)) + ")" in body.split(":=")[0], "Wrong target " + name)
        plans_seen.add(f)
        m, p = map(int, header.group(2, 3))
        require(0 < m <= 32 and p > 0 and p*p % m == 2*p % m == 0, "Bad plan modulus")
        excluded = None
        if f in RESTRICTED:
            modulus, excluded = RESTRICTED[f]
            require(m == modulus and header[1] == "plan" and
                    header[4].strip() == f"(fun r => decide (r%{m} ≠ {excluded}))",
                    "Unexpected excluded class " + name)
        else:
            require(header[1] == "all_plan" and not header[4].strip(), "Restricted plan " + name)
        covered = set()
        for up, source, record in data(raw):
            require(type(up) is bool, "Unexpected direction " + name)
            g = tuple(source)
            a, b = (f, g) if up else (g, f)
            k, mod, accepted = step(stats, a, b, record, False)
            require(m % mod == 0, "Incompatible branch modulus")
            covered.update(n for n in range(m) if (k*n if up else n) % mod in accepted)
            stats["branches"] += 1
        actual = {form(f, x) % m for x in product(range(m), repeat=3)}
        require(actual - {excluded} <= covered, f"Missing classes for {f}")
        stats["plans"] += 1
    return plans_seen


def key(t):
    return "_".join(map(str, t))


def matrices():
    stats = Counter()
    files = {p.stem: p.read_text(encoding="utf8") for p in EXT.glob("*.lean")}
    ordinary = {}
    for name, count in (("RegularTable",80), ("ThreeBases",8), ("JonesPallTable",6)):
        parent = simple(stats, files[name], name == "RegularTable")
        require(len(parent) == count, "Missing transfer in " + name)
        ordinary[name] = parent
    domains = plans(stats, files["SplitRows"]) | plans(stats, files["ThreeBases"])
    require(RESTRICTED.keys() <= domains and len(domains) == stats["plans"] == 16 and
            stats["branches"] == 31, "Missing plan")
    # One downward step treats even targets for (1,48,144).
    special = re.findall(r"apply descend \(f:=\(1,12,36\)\)\s*(⟨[^⟩]*⟩)", files["FormsThree"])
    require(len(special) == 1, "Missing even branch")
    _, m, residues = step(stats, (1,12,36), (1,48,144), data(special[0]), False)
    require(m == 2 and 0 in residues, "Even targets missing")
    require(stats["steps"] == sum(len(re.findall(STEP, t)) for t in files.values()) == 126 and
            stats["base_reverse"] == 132, "Unexpected transfer total")
    for text in files.values():
        pattern = (rf"Local ({TRIPLE}) n :=\s*embedding \(f\s*:=\s*({TRIPLE})\) "
                   r"(\(\([0-9(),-]+\)\)) ")
        for G, F, M in re.findall(pattern, text):
            identity(triple(G), triple(F), data(M), 1, 1)
            stats["embeddings"] += 1
    require(stats["embeddings"] == 7, "Unexpected number of extra local maps")
    return files, stats, ordinary["RegularTable"]


def generate():
    files, stats, parent = matrices()
    locations, audited = lean_locations()
    record = (ROOT/"verification/lean-paths.log").read_text("utf8")
    table = files["RegularTable"]
    paths = re.findall(r"^PATH Octahedral\.Mordell\.jonesPall Octahedral\.(\S+)$", record, re.M)
    other = re.findall(r"^PATH Octahedral\.Seven\.tableI_regular Octahedral\.(\S+)$", record, re.M)

    def triples(section, start, end):
        block = section.split(start, 1)[1].split(end, 1)[0]
        result = [triple(x) for x in re.findall(TRIPLE, block)]
        require(len(result) == len(set(result)), "Repeated form in " + start)
        return result

    plain = triples(table, "def provedForms", "def remainingForms")
    last = triples(table, "def remainingForms", "def Remaining")
    unused = triples(files["JonesPallTable"], "def unused", "def tableI")
    initial, dependent = {}, {}
    pattern = (rf"^theorem (reg_[0-9_]+) (?:\(h : Regular ({TRIPLE})\) )?"
               rf": Regular ({TRIPLE}) :=")
    for name, hyp, value in re.findall(pattern, table, re.M):
        f = triple(value)
        require(name == "reg_" + key(f) and f not in initial and f not in dependent, name)
        if hyp:
            dependent[f] = triple(hyp)
        else:
            initial[f] = name
    require(set(initial) == set(plain) and len(plain) == 20 and len(last) == 14 and
            len(dependent) == 61 and len(unused) == 7, "Check regularity totals")
    all_forms = set(plain) | set(last) | set(dependent) | set(unused)
    require(len(all_forms) == 102 and all_forms == jones_pall(), "Table I mismatch")
    verified = json.loads((ROOT/"verification/tables.json").read_bytes())["regular"]
    require(set(map(tuple, verified)) == all_forms - set(unused), "Selection of 95 forms")
    require(set(parent) == (set(plain) | set(dependent)) - {(1,1,1)}, "Invalid parent table")
    for f in parent:
        seen = set()
        g = f
        while g in parent:
            require(g not in seen, "Cycle in matrix transfers")
            seen.add(g)
            g = parent[g]
        require(g == dependent.get(f, (1,1,1)), f"Incorrect base for {f}")
    require(len(paths) == 14 and len(other) == 7, "Missing proof paths")

    def link(name):
        full = "Octahedral." + name
        require(full in audited and locations[full][0] == "theorem", "Unaudited result " + name)
        return f"[`{name}`](../{locations[full][1]})"

    def row_name(f, where, prefix):
        name = prefix + key(f)
        text = files[where]
        expected = "(" + ",".join(map(str, f)) + ")"
        require("theorem regular_" + key(f) + " : Regular " + expected + " :=" in text,
                "Wrong target for " + name)
        return name

    lines = [
        "# Regularity of the 102 diagonal forms",
        "",
        "For a triple $(a,b,c)$ the quadratic form is $a x^2+b y^2+c z^2$. "
        "In [Theorem 3.1](../paper/sections/03-regular.tex#L9), regularity means that every positive integer "
        "represented over each ring of prime-adic integers is represented over the integers. "
        f"{link('Paper.jones_pall')} proves this for every entry of the transcribed list. "
        f"{link('Paper.local_iff')} identifies the local condition with congruences modulo every "
        "positive integer. Lean names omit the prefix `Octahedral.`.",
        "",
        "The covering uses 95 forms. In the original transfer calculation 20 were already "
        "established and 61 reduced to cases in a list of 14. The following tables group the "
        "102 forms by proof, beginning with those 14 cases. The final seven rows complete "
        "Table I of Jones and Pall. No classification of other forms is needed.",
        "",
        "## The fourteen base cases",
        "",
        "The second column gives the unconditional theorem. The third column identifies the "
        "step used in the proof of the list, as recorded by the "
        "[check of compiled proof terms](../verification/lean-paths.log). Some steps have "
        f"hypotheses. {link('Split.remaining_of_bases')} assembles them and "
        f"{link('Mordell.remaining')} supplies all three starting forms.",
        "",
        "| Coefficients | Unconditional theorem | Step used in the construction |",
        "| --- | --- | --- |",
    ]
    for f, path in zip(last, paths):
        named = row_name(f, "JonesPallProof", "Mordell.regular_")
        require(path.endswith("_" + key(f)), "Wrong row in proof paths")
        lines.append(f"| {f} | {link(named)} | {link(path)} |")
    lines.extend([
        "",
        "The three starting forms also occur as targets of conditional transfers below. "
        "The construction starts from independent regularity proofs for "
        f"$(1,1,3)$ in {link('Mordell.base_three')}, $(1,2,5)$ in {link('Mordell.base_ten')} "
        f"and $(1,3,10)$ in {link('Mordell.base_thirty')}. "
        "This distinction matters when following the arrows through the table.",
        "",
        "## Twenty forms from three squares",
        "",
        f"Start with {link('three_regular')}. For each other line the third column gives the form "
        "used immediately before the matrix transfer. All declarations here have no "
        "regularity premise.",
        "",
        "| Coefficients | Theorem | Immediate source |",
        "| --- | --- | --- |",
    ])
    for f in plain:
        lines.append(f"| {f} | {link('Transfer.reg_' + key(f))} | {parent.get(f, 'Three squares')} |")
    lines.extend([
        "",
        "## Sixty-one transfers with their premises supplied",
        "",
        "The immediate source and the hypothesis can differ when there are intermediate "
        "steps. The final column links to the unconditional proof of the hypothesis. "
        f"{link('Mordell.all_forms')} gives the resulting theorem for the 95 entries.",
        "",
        "| Coefficients | Conditional theorem | Immediate source | Proof of the hypothesis |",
        "| --- | --- | --- | --- |",
    ])
    for f, base in sorted(dependent.items()):
        proof = link("Mordell.regular_" + key(base))
        lines.append(f"| {f} | {link('Transfer.reg_' + key(f))} | {parent[f]} | {proof} |")
    lines.extend([
        "",
        "## The seven additional entries",
        "",
        f"{link('Seven.tableI_regular')} adds these entries. The proof of $(1,1,21)$ "
        "uses the determinant 21 calculation. The remaining six use matrix transfers.",
        "",
        "| Coefficients | Unconditional theorem |",
        "| --- | --- |",
    ])
    for f, path in zip(unused, other):
        name = row_name(f, "SevenRegular" if f == (1,1,21) else "JonesPallTable", "Seven.regular_")
        require(name == path, "Wrong path for extra entry")
        lines.append(f"| {f} | {link(name)} |")
    lines.extend([
        "",
        "## Independent finite calculations",
        "",
        "Run `python -B scripts/check_regularity.py` at the repository root. The "
        "[script](../scripts/check_regularity.py) reads the literal data in the Lean sources. "
        "It traces the 80 transfers in the original table to their starting forms and checks "
        "all 132 return matrices there. It also checks eight transfers in `ThreeBases`, "
        "six extra transfers, 31 branches of 16 residue tests and one descent on even integers.",
        "",
        "For each matrix, evaluating the two quadratic forms on the three coordinate "
        "vectors and their three pairwise sums determines every coefficient. For the "
        "divisibility checks the script uses the full cube modulo the least common multiple "
        "of the denominator and the congruence modulus. This permits comparison with Lean's "
        "shorter periods. The four restricted tests omit precisely the classes treated by "
        "binary descent or rotations. The calculation also checks seven local embeddings.",
        "",
        f"The {stats['steps']} transfer steps use {stats['reverse']} return matrices. "
        f"Of {stats['vectors']:,} residue vectors, {stats['marked']:,} belong to the return "
        "classes and all have a valid integral image. The script checks the finite matrix "
        "data. The [Lean verification](lean-bridge.md) also checks the arguments about "
        "arbitrary integers, including the four exceptional classes.",
        "",
    ])
    return "\n".join(lines), stats


def check(write=False):
    rendered, stats = generate()
    if write:
        INDEX.write_bytes(rendered.encode("utf8"))
    require(INDEX.read_text("utf8") == rendered, "Stale docs/regularity.md")
    print("PASS all 102 entries, 14 base cases, 80 transfer chains and 7 additional entries")
    print("PASS finite matrix checks", dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    check(parser.parse_args().write)
