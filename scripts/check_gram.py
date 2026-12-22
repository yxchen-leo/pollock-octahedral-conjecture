"""Recheck the finite parts of the four determinant arguments in Section 9.

Pure Python. We derive the permitted congruences directly from the forms,
try every unit class in the parameter search, and test minors of reduced
matrices directly on pairs of vectors. The code reads no Lean search data.
"""
from itertools import product
from math import gcd, prod
from pathlib import Path
import re

# diagonal entries, period, nonzero allowed residues for n at odd bad primes
FORMS = {
    3:  ((1, 1, 3), 24, {3: {3}}),
    10: ((1, 2, 5), 80, {5: {5, 20}}),
    30: ((1, 3, 10), 240, {3: {3}, 5: {10, 15}}),
    21: ((1, 1, 21), 168, {3: {3}, 7: {21, 35, 42}}),
}
MINORS = {3: {1}, 5: {2, 3}, 7: {1, 2, 4}}


def require(test, message):
    if not test:
        raise ValueError(message)


def check_local(D, f, allowed):
    def value(v):
        return sum(c*x*x for c, x in zip(f, v))

    for p, wanted in allowed.items():
        found = set()
        for v in product(range(p*p), repeat=3):
            a = value(v) % (p*p)
            if a == 0:
                require(all(x % p == 0 for x in v), f"failed descent at {p} for {f}")
            elif a % p == 0:
                found.add(a)
        require(found == wanted, f"wrong residues at {p} for {f}")
        require({x*4 % (p*p) for x in wanted} == wanted, "division by four")
    if D in (30, 21):
        m = 16 if D == 30 else 8
        for v in product(range(m), repeat=3):
            a = value(v) % m
            require(a != (2 if D == 30 else 3), f"wrong dyadic exclusion for {f}")
            if a % (m//2) == 0:
                require(all(x % 2 == 0 for x in v), f"wrong dyadic descent for {f}")


def jacobi(x, n):
    """Use trial division and direct tables of square classes."""
    require(n > 0 and n % 2 and gcd(x, n) == 1, "invalid symbol")
    ans = 1
    for p in range(3, n+1, 2):
        while n % p == 0:
            n //= p
            if x % p not in {z*z % p for z in range(p)}:
                ans = -ans
    return ans


def parameters(D, M, primes, d, i, units):
    for r, k in product((1, 2), repeat=2):
        if d % r or (k == 2 and (D != 21 or r != 1)):
            continue
        s = d//r
        if D % s or gcd(k*s, r) != 1:
            continue
        ell = D//s
        if M % (4*k*s) or M % (4*ell*r):
            continue
        for u in units:
            if D == 10 and d*i % 2 == 0 and k*(u+k*s) % (2*r) == 0:
                continue
            if not all((k*s*u if s % p else ell*pow(r*i, -1, p)) % p in MINORS[p]
                       for p in primes):
                continue
            sign = (-1)**(((i-1)//2)*((u-1)//2))
            if jacobi(-ell*r, u) * sign * jacobi(-k*s, i) == 1:
                return k, r, s, ell, u
    raise ValueError(f"no parameters for D={D}, d={d}, i={i}")


def classes(D, M, allowed):
    units = [x for x in range(1, M) if gcd(x, M) == 1]
    radical = 2*prod(allowed)
    count = 0
    for d in range(1, radical+1):
        if radical % d:
            continue
        for i in units:
            a = d*i
            if (D == 21 and a % 8 == 3) or (D == 30 and a % 16 == 2):
                continue
            if any(d % p == 0 and a % (p*p) not in allowed[p] for p in allowed):
                continue
            parameters(D, M, allowed, d, i, units)
            count += 1
    return count


def reduced(D):
    for a in range(1, 5):
        for b in range(a, 11):
            for c in range(b, 4*D//(a*b)+1):
                for f, g, h in product(range(b//2+1), range(a//2+1), range(-(a//2), a//2+1)):
                    if 2*(f+g-h) > a+b:
                        continue
                    if a*b*c + 2*f*g*h - a*f*f - b*g*g - c*h*h == D:
                        yield a, b, c, f, g, h


def has_minor(G, p):
    """Compute B(x,x) B(y,y) - B(x,y)^2 directly."""
    a, b, c, f, g, h = G
    vectors = []
    for x, y, z in product(range(p), repeat=3):
        u, v, w = a*x+h*y+g*z, h*x+b*y+f*z, g*x+f*y+c*z
        q = (u*x+v*y+w*z) % p
        for r, s, t, j in vectors:
            if (q*j - (u*r+v*s+w*t)**2) % p in MINORS[p]:
                return True
        vectors.append((x, y, z, q))
    return False


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "scripts/PaperCounts.lean"


def arithmetic_names():
    text = SOURCE.read_text("utf8")
    names = ["Octahedral.PaperCounts." + n for n in re.findall(r"^theorem (\w+)", text, re.M)]
    require(re.findall(r"^import (.+)", text, re.M) == ["Init"], "unexpected count proof imports")
    require(len(set(names)) == len(names) == 15 and
            re.findall(r"^#print axioms (\S+)", text, re.M) == names, "count proof inventory")
    require(not re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe|run_tac|ofReduceBool|"
                          r"ofReduceNat|implemented_by|extern)\b", text), "count proof primitive")
    return names


def replay_counts(args):
    """Recompute the two count columns in a fresh Lean directory without Mathlib."""
    import os
    import sys
    import tempfile
    sys.path.insert(0, str(ROOT / "lean/Extension"))
    import check as core
    base = core.base
    names = arithmetic_names()
    tool = args.lean_bin or Path(base.execute(["lean", "--print-prefix"]).strip()) / "bin"
    tool = tool.resolve()
    lean = tool / ("lean" + base.EXE)
    version = base.execute([lean, "--version"]).strip()
    require("version " + base.CONFIG["lean"] + "," in version, "Unexpected Lean version")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="pollock-counts-", dir=args.tmp) as tmp:
        work = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(work), LEAN_SYSROOT=str(tool.parent),
                   PATH=str(tool) + os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="1",
                   TEMP=str(work), TMP=str(work), TMPDIR=str(work), MIMALLOC_PURGE_DELAY="0")
        print("COMPILE PaperCounts", flush=True)
        msg = base.execute([lean, "-j1", "-DElab.async=false", "-R", SOURCE.parent,
                            "-o", work / "PaperCounts.olean", SOURCE], env)
        require("warning:" not in msg and "error:" not in msg, "Diagnostics from PaperCounts\n" + msg)
        core.extra_audit(msg, names)
        print(msg.strip(), flush=True)
        print("REPLAY leanchecker -v --fresh PaperCounts", flush=True)
        checked = base.execute([tool / ("leanchecker" + base.EXE), "-v", "--fresh", "PaperCounts"], env)
        require("replaying PaperCounts with --fresh" in checked, "Missing count proof replay")
        core.dependency_walk(env, tool, "PaperCounts", ["PaperCounts"])
        print("PASS Table 4 domains and cardinalities", flush=True)


def main():
    arithmetic_names()
    statements = SOURCE.read_text("utf8").splitlines()
    rows = []
    for D, (f, M, odd) in FORMS.items():
        require(prod(f) == D and M == 8*D, "determinant or period mismatch")
        check_local(D, f, odd)
        count = classes(D, M, odd)
        all_grams = list(reduced(D))
        marked = [G for G in all_grams if (D != 10 or any(x % 2 for x in G[:3]))
                  and all(has_minor(G, p) for p in odd)]
        require(marked == [(*f, 0, 0, 0)], f"remaining matrices {marked}")
        for label, value in (("pairs", count), ("matrices", len(all_grams))):
            term = f"({label} {D})"
            signature = f"theorem {label}_{D} : {term}.Nodup ∧ {term}.length = {value} := by"
            require(statements.count(signature) == 1, "Lean statement mismatch " + signature)
        diag = ",".join(map(str, f))
        rows.append(f"{D}&{M}&{count}&{len(all_grams)}&$({diag})$" + r"\\")
        print(f"PASS determinant {D}, {count} residue classes, "
              f"{len(all_grams)} matrices in bounds, unique survivor {f}")

    path = Path(__file__).resolve().parents[1] / "paper/sections/09-kernel.tex"
    table = path.read_text("utf8").split(r"\label{tab:gram}")[1]
    body = table.split(r"\midrule")[1].split(r"\bottomrule")[0]
    require(body.strip().splitlines() == rows, "Table 4 differs from the computation")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also compile and replay PaperCounts.lean")
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--tmp", type=Path)
    args = parser.parse_args()
    main()
    if args.lean:
        replay_counts(args)
