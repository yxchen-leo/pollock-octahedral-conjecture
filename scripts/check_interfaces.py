"""Check the links among the paper's constants, the data and Lean.

Uses only Python's standard library. A check of a transcription cannot
verify the classical theorem or replace the covering computation.
"""
from itertools import combinations_with_replacement
import json
from math import prod
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'computations'
sys.path.insert(0, str(SRC))
from tables import jones_pall


def require(ok, why):
    if not ok:
        raise SystemExit('FAIL ' + why)


def octa(i):
    return (2*i**3 + i)//3


def check_forms():
    table = jones_pall()
    bad = {t for t in table if prod(t) % 7 == 0}
    used = table - bad - {(1, 12, 36)}
    require((len(table), len(bad), len(used)) == (102, 6, 95), 'Jones-Pall subset')
    require(all(30**16 % prod(t) == 0 for t in used), 'extra prime factor')
    selected = set()
    for stage, count, pairs in [(1, 585, 660), (2, 947, 1064)]:
        dataset = json.loads((SRC / f'forms{stage}.json').read_bytes())
        require(len({tuple(f) for f, _ in dataset}) == len(dataset) == count,
                'distinct triples')
        require(sum(len(opts) for _, opts in dataset) == pairs, 'pair count')
        for f, opts in dataset:
            require(opts and len(f) == 3 and all(1 <= a <= 240 for a in f),
                    'coefficient bounds')
            for h, g in opts:
                require(h > 0 and 62208 % h == 0, 'scale')
                selected.add(tuple(g))
    require(used == selected, 'union of the two data sets')
    saved = json.loads((ROOT / 'verification/tables.json').read_bytes())
    require([tuple(x) for x in saved['regular']] == sorted(used), 'regularity record')
    triple = r'\((\d+),(\d+),(\d+)\)'
    for file, copies in [('OctahedralLarge', 2), ('RegularTransfer', 1)]:
        source = (ROOT / 'lean' / (file + '.lean')).read_text(encoding='utf8')
        values = [tuple(map(int, g)) for g in re.findall(triple, source)]
        require(values == sorted(used) * copies, 'Lean list in ' + file)
    print('PASS 102 classical entries, 95 selected, three matching Lean lists')


def check_sums():
    vals = [octa(x) for x in range(1, 8)]
    require(octa(8) > 250, 'small cutoff')
    exact = {sum(s) for s in combinations_with_replacement(vals, 7)}
    misses = sorted(set(range(1, 251)) - exact)
    require(len(misses) == 85 and misses[-1] == 250, 'positive exceptions')
    saved = json.loads((ROOT / 'verification/exceptions.json').read_bytes())
    require(saved == misses, 'exception list')
    padded = {sum(s) for s in combinations_with_replacement([0, *vals], 7)}
    require(set(range(251)) <= padded, 'small zero-allowed representations')
    require(17 not in {sum(s) for s in combinations_with_replacement([0, *vals], 6)},
            'necessity of seven')
    require(octa(7442)-1 < 2**38 <= octa(7443)-1, 'shift cutoff')
    right = 2**38 - 1
    for a, left in [(370727, 14169), (130323942, 14169)]:
        require(2*a*(a+1) <= right - left, 'five-to-seven extension')
        right += octa(a+1) - 1
    require(right + 7 == 1475643280855662681412611 > 2**80, 'overlap')
    s = 2**26
    t = s//4
    xs = (32034901, 16950369, 18)
    fs = (3, 3, 4)
    rhs = 2**80 - octa(s) - 2*sum(octa(f*t) for f in fs)
    require(rhs == 4*t*sum(f*x*x for f, x in zip(fs, xs)) ==
            4*t*3940649673949182, 'endpoint quotient')
    indices = [s] + [f*t+d*x for f, x in zip(fs, xs) for d in (-1, 1)]
    require(min(indices) > 0 and sum(map(octa, indices)) == 2**80, 'endpoint example')
    print('PASS 85 positive exceptions, small sums, overlap and the example at 2^80')


if __name__ == '__main__':
    check_forms()
    check_sums()
