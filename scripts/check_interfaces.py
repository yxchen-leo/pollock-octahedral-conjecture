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
        limit, bound = (192, 432) if stage == 1 else (240, 720)
        for f, opts in dataset:
            require(opts and len(f) == 3 and all(1 <= a <= limit for a in f),
                    'coefficient bounds')
            for h, g in opts:
                require(0 < h <= bound and 62208 % h == 0, 'scale')
                selected.add(tuple(g))
    require(used == selected, 'union of the two data sets')
    saved = json.loads((ROOT / 'verification/tables.json').read_bytes())
    require([tuple(x) for x in saved['regular']] == sorted(used), 'regularity record')
    triple = r'\((\d+),(\d+),(\d+)\)'
    for file, copies in [('OctahedralLarge', 2), ('RegularTransfer', 1)]:
        source = (ROOT / 'lean' / (file + '.lean')).read_text(encoding='utf8')
        values = [tuple(map(int, g)) for g in re.findall(triple, source)]
        require(values == sorted(used) * copies, 'Lean list in ' + file)
    extra = (ROOT / 'lean/Extension/JonesPallTable.lean').read_text(encoding='utf8')
    line = next(x for x in extra.splitlines() if x.startswith('def unused :'))
    rest = [tuple(map(int, g)) for g in re.findall(triple, line)]
    require(len(rest) == 7 and set(rest) == table - used, 'unused Table I entries')
    transfers = (ROOT / 'lean/Extension/RegularTable.lean').read_text(encoding='utf8')
    part = transfers.split('def remainingForms', 1)[1].split('def Remaining', 1)[0]
    roots = [tuple(map(int, g)) for g in re.findall(triple, part)]
    proof = (ROOT / 'lean/Extension/JonesPallProof.lean').read_text(encoding='utf8')
    named = re.findall(r'^theorem regular_(\d+)_(\d+)_(\d+) : Regular \((\d+),(\d+),(\d+)\)',
                       proof, re.M)
    require(len(roots) == len(set(roots)) == len(named) == 14 and set(roots) <= used and
            all(name[:3] == name[3:] for name in named) and
            {tuple(map(int, name[:3])) for name in named} == set(roots), '14 regularity cases')
    print('PASS 102 classical entries, 95 selected, 7 unused, 14 named regularity proofs')


def check_sums():
    vals = [octa(x) for x in range(1, 8)]
    require(octa(8) > 250, 'small cutoff')
    exact = {sum(s) for s in combinations_with_replacement(vals, 7)}
    misses = sorted(set(range(1, 251)) - exact)
    require(len(misses) == 85 and misses[-1] == 250, 'positive exceptions')
    saved = json.loads((ROOT / 'verification/exceptions.json').read_bytes())
    require(saved == misses, 'exception list')
    formal = (ROOT / 'lean/Extension/PaperSums.lean').read_text('utf8')
    transcription = re.search(r'def exceptionList : List ℕ :=\s*\[([0-9,\s]+)\]', formal)
    require(transcription is not None and [int(x) for x in transcription[1].split(',')] == saved,
            'Lean and JSON exception lists differ')
    statement = (ROOT / 'scripts/PolynomialStatement.lean').read_text('utf8')
    literal = re.search(r'def omissions : List Nat :=\s*\[([0-9,\s]+)\]', statement)
    require(literal is not None and [int(x) for x in literal[1].split(',')] == saved,
            'Independent polynomial exception list differs')
    padded = {sum(s) for s in combinations_with_replacement([0, *vals], 7)}
    require(set(range(251)) <= padded, 'small zero-allowed representations')
    require(17 not in {sum(s) for s in combinations_with_replacement([0, *vals], 6)},
            'necessity of seven')
    require(octa(7442)-1 < 2**38 <= octa(7443)-1, 'shift cutoff')
    right = 2**38 - 1
    saved = json.loads((ROOT / 'verification/finite.json').read_bytes())['intervals']
    require(misses == saved['positive_exceptions_through_250'], 'saved small exceptions')
    for index, (a, left) in enumerate([(370727, 14169), (130323942, 1503)]):
        require(2*a*(a+1) <= right - left < 2*(a+1)*(a+2), 'shifted extension endpoint')
        right += octa(a+1) - 1
        require(saved['shifted_interval_extensions'][index] == [left, a, right], 'extension record')
    require(right + 7 == 1475643280855662681412611 > 2**80, 'overlap')
    proposition = (ROOT / 'paper/sections/02-finite.tex').read_text('utf8')
    proposition = proposition.split(r'\label{prop:small}', 1)[1].split(r'\end{prop}', 1)[0]
    printed_bounds = [int(t) for t in re.findall(r'\d+', proposition)]
    require(printed_bounds == [misses[-1]+1, right+7, misses[-1], len(misses)],
            'Proposition 2.3 endpoints or exception count differ')
    s = 2**26
    t = s//4
    xs = (32034901, 16950369, 18)
    fs = (3, 3, 4)
    rhs = 2**80 - octa(s) - 2*sum(octa(f*t) for f in fs)
    require(rhs == 4*t*sum(f*x*x for f, x in zip(fs, xs)) ==
            4*t*3940649673949182, 'endpoint quotient')
    indices = [s] + [f*t+d*x for f, x in zip(fs, xs) for d in (-1, 1)]
    require(min(indices) > 0 and sum(map(octa, indices)) == 2**80, 'endpoint example')
    # The coordinate lists are literal data in the independent Lean example.
    # Read them in prime order and check the exact values and row boundaries.
    from check_witness import check
    witness = json.loads((ROOT/'verification/threshold.json').read_bytes())
    target = check(witness)
    require(witness['n'] == 2**80 and witness['scale'] == s and witness['x'] == 8*s and
            witness['J'] == 7*(2**25) and witness['w'] == 2**23 and witness['f'] == list(fs) and
            (target['u'], target['t'], target['M']) == (s, t, 3940649673949182),
            'threshold parameter choices')
    example = (ROOT/'scripts/PaperAlignment.lean').read_text('utf8')
    body = example.split('private theorem cutoff_local', 1)[1].split('def CutoffParameters', 1)[0]
    blocks = body.split('test_rows ')[1:]
    rows = [[list(map(int, v)) for v in re.findall(r'\((\d+),(\d+),(\d+)\)', block)]
            for block in blocks]
    require([len(g) for g in rows] == [16, 9, 25] and rows == witness['local'],
            '50 threshold witnesses in the Lean example')
    tex = (ROOT/'paper/sections/05-reduction.tex').read_text('utf8').split(r'\label{ex:cutoff}', 1)[1]
    terms = tex.split(r'\begin{array}{rrrr}', 1)[1].split(r'\end{array}', 1)[0]
    require([int(v) for v in re.findall(r'\d+', terms)] == indices,
            'seven displayed indices at the threshold')
    formula = '+'.join(f'{f}'+r'\cdot'+f'{x}^2' for f, x in zip(fs, xs))
    require('3940649673949182='+formula in ''.join(tex.split()),
            'displayed ternary representation')
    y, z, scale, x, e = witness['grid']
    fixed = (f's={scale}', f'e={e}', f'y={y}', f'z={z}', f"r={witness['r']}",
             'c=R-1', '(h,g)=(1,(3,3,4))')
    require(all('$' + formula + '$' in tex for formula in fixed)
            and witness['h'] == 1 and witness['g'] == list(fs)
            and x == witness['x'] and e == witness['e'] and witness['c'] == 2**25-1,
            'parameters printed in Example 5.2')
    parameters = example.split('def CutoffParameters : Prop :=', 1)[1].split(
        'private theorem cutoff_parameters', 1)[0]
    literals = [f'let {k} := {v}' for k, v in [('e', e), ('y', y), ('z', z)]]
    require(all(a in parameters for a in literals)
            and f"(R-1) 3 {witness['r']} ![3,3,4]" in parameters,
            'Lean parameters in Example 5.2')
    print('PASS threshold parameters, 50 local witnesses and seven printed indices')
    print('PASS 85 positive exceptions, small sums, overlap and the example at 2^80')


def check_paper_numbers():
    """Read the printed numerical rows themselves, including empty entries."""
    sections = ROOT / 'paper/sections'
    records = ROOT / 'verification'

    def read(name):
        return json.loads((records / (name + '.json')).read_bytes())

    def source(name):
        return (sections / (name + '.tex')).read_text(encoding='utf8')

    def rows(text):
        return [[x.strip() for x in row[:-2].split('&')] for row in text.splitlines()
                if re.fullmatch(r'[\d& .-]+\\\\', row) and '&' in row]

    def fields(values):
        return list(map(str, values))

    data = read('finite')
    exact = data['intervals']
    finite = source('02-finite')
    printed = rows(finite.split(r'\end{table}', 1)[0])
    expected = []
    for k in ('5', '6', '7'):
        expected.append([k, *fields(exact['small_shifted'][k]),
                         *['---' if n == -1 else str(n) for n in exact['small_nonnegative'][k]]])
    require(printed == expected, 'Table 1 omissions')
    ex = exact['shifted_interval_extensions']
    for k, (left, a, upper) in enumerate(ex, start=5):
        v = 2**38-1 if k == 5 else ex[0][-1]
        row = '&'.join(fields([k, left, v, a, upper]))
        require(row in finite, 'shifted interval row ' + str(k))
    for tag, keys in [('positive_residuals', ['tuples', 'width', 'holes', 'visits']),
                      ('positive_five', ['triples', 'samples'])]:
        numbers = dict(re.findall(r'(\w+)=(\d+)', ' '.join(data[tag])))
        for key in keys:
            require('$' + numbers[key] + '$' in finite.replace(r'\,', '') or
                    '=' + numbers[key] + '$' in finite, 'finite calculation ' + key)
    bands = read('bands')
    expected = [fields([*row['four'], row['a'], row['five'][1]]) for row in bands['bands']]
    require(rows(source('08-audit')) == expected, 'five bands of four-sums')
    actual = rows(source('counts'))
    for name in ['direct', 'grouped']:
        d = read(name)

        def show(level, row):
            seen, passed, _ = row
            return fields((level, seen, passed, seen-passed))

        low = [show(j, r) for j, r in enumerate(d['levels'], 6)]
        high = [show(j, r) for j, r in enumerate(d['final']['levels'], 6) if r[0]]
        require(len(low) == 4 and len(high) == 8 and not d['final']['unresolved'], name + ' counts')
        require(actual == [(low[i] if i < len(low) else ['']*4) + h
                           for i, h in enumerate(high)], name + ' Table 3')
        for i, (title, start, j, k) in enumerate([('First', 6, 6, 4), ('Second', 9, 8, 5)], 1):
            b, v, last = d['stage'+str(i)][:3]
            forms = json.loads((SRC / f'forms{i}.json').read_bytes())
            row = '&'.join(fields([title, f'{start}--{last}', b, v, j, k, len(forms),
                                   sum(len(x) for _, x in forms)]))
            require(row in source('07-algorithm'), name + ' Table 2')
    # Numerical bounds in the manuscript use exact integers here.
    R, B = 2**25, 2**8*3**5*5
    C = R*3**13
    require((R, B, C, 12*B*C) == (33554432, 311040, 53496602689536, 199674999606639329280),
            'cover constants')
    require((29*R//16, 117*R//32, 8*R) == (60817408, 122683392, 268435456), 'grid bounds')
    require((117-58)*256 == 15104 and 118*512*12 == 724992, 'subdivision')
    m = 3**18
    require(3*m == 1162261467 and (3*m)**2 + 2*(3*m)*(12*R) + 4*(3*240**3)*(3*m) < 2**62
            and 4*m*m + m < 2**60, 'modular arithmetic bounds')
    require((2*3+6)*240**3*(2*R)**3 + (12*R+1)**3 + 2**29 < 2**106, 'cube bound')
    require(28*2**46 < 2**53 and R**3 == 2**(29+46), 'real margin')
    print('PASS paper tables, interval endpoints, finite counts, integer bounds and grid constants')


if __name__ == '__main__':
    check_forms()
    check_sums()
    check_paper_numbers()
