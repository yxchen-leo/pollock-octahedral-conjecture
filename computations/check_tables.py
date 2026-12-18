"""Recheck both local tables, including every partial-precision entry."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from math import prod
import argparse
import json
import os
import re

from verify import compile_c, generate, invoke, save, SRC


def lines(x):
    return '{' + ','.join(map(str, x)) + '}'


def check_data(stage, forms, build):
    dataset = json.loads((SRC / f'forms{stage}.json').read_bytes())
    assert len(dataset) == [585, 947][stage-1]
    assert len({tuple(v) for v, _ in dataset}) == len(dataset)
    out = ['typedef struct {int f[3],num,scaled[2][3];} Input;',
           'static const Input inputs[]={']
    num = 0
    for f, options in dataset:
        assert len(f) == 3 and 0 < f[0] <= f[1] <= f[2] <= 240
        assert len(options) in (1, 2)
        scaled = []
        for h, g in options:
            assert tuple(g) in forms and h > 0 and 62208 % h == 0
            assert all(isinstance(v, int) and v > 0 for v in [h, *f, *g])
            assert 30**16 % prod(g) == 0
            targets = tuple(h*b for b in g)
            assert max(targets) <= 25920
            # Test by multiplication, independent of the square-root test.
            multiples = [{a*x*x for x in range(1, 162)} for a in f]
            assert any(all(v in bag for v, bag in zip(t, multiples))
                       for t in permutations(targets))
            scaled.append(lines(targets))
            num += 1
        out.append(lines([lines(f), len(options), lines(scaled)]) + ',')
    (build / f'choices{stage}.h').write_text('\n'.join(out + ['};', '']), encoding='ascii')
    return num


def audit(arg):
    mod = (SRC.parent / 'lean/OctahedralLarge.lean').read_text(encoding='utf8')
    a, b = mod.split('(A,B,C) ∈ [')[1:]
    lists = []
    for q in [a, b]:
        entries = re.findall(r'\((\d+),(\d+),(\d+)\)', q.split(']')[0])
        lists.append([tuple(map(int, e)) for e in entries])
    assert lists[0] == lists[1] and len(set(lists[0])) == len(lists[0]) == 95
    forms = generate(arg.build)
    assert lists[0] == forms
    results = []
    for i in (1, 2):
        count = check_data(i, forms, arg.build)
        cc = compile_c(arg, 'check_tables.c', f'test{i}', [] if i == 1 else ['HIGH'])
        rc, log = invoke([cc])
        assert rc == 0
        digest = sha256((arg.build / f'local{i}.h').read_bytes()).hexdigest()
        results.append(dict(log=log.strip(), options=count, header_sha256=digest))
        print(log.strip(), flush=True)
    if arg.record:
        save(arg.record, results)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    p.add_argument('--trap', action='store_true')
    p.add_argument('--record', type=Path)
    args = p.parse_args()
    with TemporaryDirectory(prefix='check-local-', dir=Path.cwd()) as d:
        args.build = Path(d)
        audit(args)
