"""Recompute the finite and large-range checks. Python 3.10+ and GCC or Clang."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile

from check_positive import check as positive_endpoints
from tables import generate

SRC = Path(__file__).resolve().parent
GRID = 25
UNITS = 1 << GRID
ROWS = range(116, 234)


def digest(b):
    return sha256(b).hexdigest()


def encode(s):
    return s.replace('\r\n', '\n').encode('ascii')


def write(path, s):
    path.write_bytes(encode(s))


def save(path, obj):
    write(path, json.dumps(obj, indent=2, sort_keys=True) + '\n')


def invoke(cmd, **kwargs):
    p = subprocess.run([str(x) for x in cmd], capture_output=True,
                       creationflags=0x08004000 if os.name == 'nt' else 0, **kwargs)
    if p.returncode not in (0, 2) or p.stderr:
        raise RuntimeError((p.returncode, p.stderr.decode(errors='replace')[:1000]))
    return p.returncode, p.stdout.decode('ascii').replace('\r\n', '\n')


def compile_c(arg, source, target, defines):
    binary = arg.build / (target + ('.exe' if os.name == 'nt' else ''))
    flags = ['-std=c11', '-O3', '-Wall', '-Wextra']
    if arg.trap:
        flags.append('-ftrapv')
    if 'leanc' in Path(arg.cc).name:
        flags.append('-DSMALL_CRT')
    flags += ['-D' + key for key in defines]
    cmd = [arg.cc, *flags, '-I', arg.build, SRC / source, '-o', binary]
    subprocess.run([str(x) for x in cmd], check=True)
    return binary


def finite(arg):
    record = {'intervals': positive_endpoints()}
    for label in ['pollock_five', 'pollock_residuals', 'positive_five', 'positive_residuals']:
        exe = compile_c(arg, label+'.c', label, [])
        rc, text = invoke([exe])
        assert rc == 0 and '274877906943' in text
        assert ('14168' if label.startswith('positive') else '11579') in text
        record[label] = text.splitlines()
        print(label, text.splitlines()[-1], flush=True)
    save(arg.out/'finite.json', record)


def derivatives(j):
    return sorted({(6*x*x+1) % (2 << j) for x in range(2 << j)})


def decode(label, code, data, refinement, starts):
    """Count every cell, including unresolved cells before subdivision."""
    j, bound, lo, hi = (8, 18, 9, 17) if refinement else (6, 14, 6, 9)
    lines = data.splitlines()
    classes = derivatives(j)
    assert lines[0] == 'A ' + ' '.join(map(str, classes))
    summary, = (l for l in lines if l.startswith('S '))
    _, part, work, residual_count, *stats = summary.split()
    assert int(part) == label and int(work) > 0 and len(stats) == hi-5
    counts = [list(map(int, s.split('/'))) for s in stats]
    assert counts[:lo-6] == [[0, 0, 0] for _ in range(lo-6)]
    cells = starts
    for seen, passed, stopped in counts[lo-6:]:
        assert seen == cells and 0 <= passed <= seen and 0 <= stopped <= seen-passed
        cells = 4*(seen-passed)
    assert cells == 4*int(residual_count)
    assert code == (2 if cells else 0)
    tree = [list(map(int, s.split()[1:])) for s in lines if s.startswith('K ')]
    assert [w[0] for w in tree] == list(range(bound+1))
    assert sum(t[1] for t in tree) <= int(work)
    todo = []
    for line in lines:
        if line.startswith('U '):
            level, y, z, mask = map(int, line.split()[1:])
            assert level == hi
            width = UNITS >> level
            assert not (y % width or z % width)
            assert y >> (GRID-6) in ROWS and 0 <= z < 8*UNITS
            assert refinement or y >> (GRID-6) == label
            assert 0 < mask < 1 << len(classes)
            for i, a in enumerate(classes):
                if mask & (1 << i):
                    todo.append((level, y, z, a))
    assert len(todo) == len(set(todo)) == int(residual_count)
    report = dict(index=label, nodes=int(work), levels=counts, unresolved=len(todo),
                  log_sha256=digest(encode(data)))
    return report, todo


def cover(arg, mode):
    # The work caps affect subdivision and never imply success.
    high = [13, 25, 17, 1800, 20000, 6]
    low = [10, 24, 9, 333, 4444]
    defines = ['GROUPED']
    if mode == 'direct':
        high = [13, 25, 17, 48601, 540001, 6]
        low = [10, 24, 9, 9000, 120000]
        defines = []
    stage1 = compile_c(arg, 'cover.c', mode+'1', defines)
    stage2 = compile_c(arg, 'cover.c', mode+'2', defines+['HIGH'])
    initial = 512*len(derivatives(6))
    assert initial == 6144 and len(ROWS)*initial == 724992

    logdir = arg.out / (mode + '-rows')
    logdir.mkdir()

    def run(i):
        rc, text = invoke([stage1, *low, i, i+1])
        row, todo = decode(i, rc, text, False, initial)
        write(logdir / f'{i}.txt', text)
        print(mode, i, 'refine', len(todo), flush=True)
        return row, todo

    rows = []
    refine = []
    with ThreadPoolExecutor(max_workers=arg.jobs) as pool:
        for row, todo in pool.map(run, ROWS):
            rows.append(row)
            refine.extend(todo)
    assert [w['index'] for w in rows] == list(ROWS)
    assert len(set(refine)) == len(refine)
    raw = encode(''.join('%d %d %d %d\n' % w for w in refine))
    (arg.out/(mode+'-residuals.txt')).write_bytes(raw)
    expand = {a: sum(b%128 == a for b in derivatives(8)) for a in derivatives(6)}
    assert min(expand.values()) >= 1 and sum(expand.values()) == len(derivatives(8))
    lifted = sum(expand[a] for _, _, _, a in refine)
    rc, text = invoke([stage2, *high], input=raw)
    write(arg.out/(mode+'-last.txt'), text)
    last, todo = decode(len(refine), rc, text, True, lifted)
    assert not todo and rc == 0
    totals = [[sum(row['levels'][i][k] for row in rows) for k in range(3)] for i in range(4)]
    record = dict(method=mode, stage1=low, stage2=high, initial=initial*len(ROWS),
                  levels=totals, unresolved=len(refine), lifted=lifted,
                  residuals_sha256=digest(raw), final=last, rows=rows)
    save(arg.out/(mode+'.json'), record)
    print(mode, 'complete:', len(rows), 'rows,', len(refine), 'residuals,',
          lifted, 'lifts,', len(todo), 'uncovered', flush=True)
    return raw


def main():
    if not __debug__:
        raise SystemExit('Checks require assertions. Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--method', choices=['direct', 'grouped', 'both'], default='grouped')
    parser.add_argument('--part', choices=['finite', 'cover', 'tables', 'all'], default='all')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--trap', action='store_true', help='ask the compiler to trap signed overflow')
    arg = parser.parse_args()
    if arg.jobs < 1:
        parser.error('--jobs must be positive')
    arg.out = arg.out.resolve()
    arg.out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='octa-', dir=arg.out) as directory:
        arg.build = Path(directory)
        if arg.part in ('tables', 'cover', 'all'):
            triples = generate(arg.build)
            assert len(triples) == 95
            hashes = [digest((arg.build/f'local{i}.h').read_bytes()) for i in (1, 2)]
            save(arg.out/'tables.json', dict(regular=triples, hashes=hashes))
            print('Recomputed the two local tables.', flush=True)
        if arg.part in ('finite', 'all'):
            finite(arg)
        if arg.part in ('cover', 'all'):
            if arg.method == 'both':
                a = cover(arg, 'grouped')
                b = cover(arg, 'direct')
                assert a == b
            else:
                cover(arg, arg.method)
    print('Passed:', arg.part, flush=True)


if __name__ == '__main__':
    main()
