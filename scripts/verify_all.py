"""Reproduce all computations or a specified part and compare the numerical records.

The scripts use Python 3.10 or later, its standard library and a C11 compiler
with signed 128-bit integers. This command never downloads dependencies.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CALC = ROOT / 'computations'
SAVED = ROOT / 'verification'
SCRIPTS = ROOT / 'scripts'


def run(file, *args):
    command = [sys.executable, '-B', '-E', str(file), *map(str, args)]
    subprocess.run(command, check=True, cwd=ROOT)


def compare(src, name):
    a = (src / name).read_bytes().replace(b'\r\n', b'\n')
    b = (SAVED / name).read_bytes().replace(b'\r\n', b'\n')
    if a != b:
        raise SystemExit('Mismatch: ' + name)
    print('PASS', name, flush=True)


def main():
    c = argparse.ArgumentParser(description=__doc__)
    c.add_argument('--jobs', type=int, default=2, help='parallel rows per traversal')
    c.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    c.add_argument('--part', choices=['all', 'finite', 'tables', 'cover', 'short'], default='all')
    c.add_argument('--method', choices=['both', 'direct', 'grouped'], default='both')
    c.add_argument('--out', type=Path, help='new directory to retain logs and numeric results')
    args = c.parse_args()
    if args.jobs <= 0:
        c.error('jobs must be positive')
    if sys.version_info < (3, 10):
        c.error('requires Python 3.10 or newer')
    with tempfile.TemporaryDirectory(prefix='oct-test-', dir=ROOT) as tmp:
        folder = args.out.resolve() if args.out else Path(tmp) / 'results'
        cc = ['--cc', args.cc, '--trap']
        mode = 'finite' if args.part == 'short' else args.part
        run(CALC/'verify.py', '--part', mode, '--method', args.method, '--jobs', args.jobs,
            '--out', folder, *cc)
        if mode in ('finite', 'all'):
            compare(folder, 'finite.json')
            run(SCRIPTS/'check_bands.py')
        if mode in ('tables', 'all', 'cover'):
            compare(folder, 'tables.json')
        if args.part != 'finite':
            run(CALC/'check_tables.py', '--record', folder/'local-audit.json', *cc)
            compare(folder, 'local-audit.json')
        if mode in ('cover', 'all'):
            for t in (['direct', 'grouped'] if args.method == 'both' else [args.method]):
                for suffix in ('.json', '-residuals.txt', '-last.txt'):
                    compare(folder, t + suffix)
            if args.method == 'both':
                run(SCRIPTS/'check_records.py', '--data', folder)
        print('PASS', args.part, 'all requested computations agree with the stored results.')


if __name__ == '__main__':
    main()
