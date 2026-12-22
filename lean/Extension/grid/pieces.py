"""Make disjoint groups of Lean declarations for the 15,104 grid tiles.

Each public range theorem uses only the little kernel checker in
GridEngine. The search programs are external proof generators.
"""
from pathlib import Path
import argparse
import gc
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import packets

HERE = Path(__file__).resolve().parent
EXT = HERE.parent
COUNT = 15104
WIDTH = 8
N = COUNT // WIDTH
EXE = '.exe' if os.name == 'nt' else ''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


def title(n):
    assert 0 <= n < N
    return f'GridPiece{n:04d}'


def init(work):
    for folder in ['data', 'generated', 'olean', 'log']:
        (work / folder).mkdir(parents=True, exist_ok=True)


def join_terms(terms):
    if len(terms) == 1:
        return terms[0]
    m = len(terms) // 2
    return f'(glue {join_terms(terms[:m])} {join_terms(terms[m:])})'


def part(n, work):
    name = title(n)
    return work/'data'/f'{name}.z', work/'data'/f'{name}.json'


def generate(n, work, exe):
    t0 = time.monotonic()
    name = title(n)
    archive, report = part(n, work)
    if report.is_file():
        doc = json.loads(report.read_bytes())
        if archive.is_file() and doc['archive'] == file_hash(archive):
            return
    a, b = n * WIDTH, (n + 1) * WIDTH
    lines = [packets.prolog]
    stats = []
    for i in range(a, b):
        body, rows = packets.generate(exe, i)
        stats.extend(rows)
        lines.append(body)
        gc.collect()
    comb = join_terms([f'(oneTile tile{i})' for i in range(a, b)])
    lines.append(f'public theorem piece{n} : Tiles {a} {b} :=\n  {comb}\n')
    lines.append(packets.ending)
    source = '\n'.join(lines).encode('utf8')
    data = zlib.compress(source, 3)
    archive.write_bytes(data)
    meta = dict(module=name, start=a, end=b, source=digest(source),
                archive=digest(data), stats=stats)
    report.write_bytes((json.dumps(meta, sort_keys=True) + '\n').encode())
    print('generated', n, len(stats), len(data), round(time.monotonic()-t0, 2), flush=True)


def materialize(n, work):
    archive, report = part(n, work)
    doc = json.loads(report.read_bytes())
    source = zlib.decompress(archive.read_bytes())
    assert doc['source'] == digest(source) and title(n) == doc['module']
    path = work/'generated'/f'{title(n)}.lean'
    path.write_bytes(source)
    return path, doc


def prepare_environment(work, bindir):
    extra = str(work/'olean')
    path = os.environ.get('LEAN_PATH')
    return dict(os.environ, LEAN_PATH=extra + (os.pathsep + path if path else ''),
                PATH=str(bindir)+os.pathsep+os.environ.get('PATH', ''), LEAN_NUM_THREADS='1')


def compile_one(n, work, bindir):
    t0 = time.monotonic()
    name = title(n)
    path, doc = materialize(n, work)
    target = work/'olean'/(name+'.olean')
    log = work/'log'/(name+'.txt')
    status = work/'log'/(name+'.json')
    exe = bindir / ('lean'+EXE)
    flags = getattr(subprocess, 'CREATE_NO_WINDOW', 0) | getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0)
    env = prepare_environment(work, bindir)
    cmd = [str(exe), '-j1', '-DElab.async=false', '-R', '.', '-o', str(target), path.name]
    r = subprocess.run(cmd, cwd=path.parent, env=env, creationflags=flags,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_bytes(r.stdout)
    elapsed = round(time.monotonic() - t0, 3)
    if r.returncode or b'warning:' in r.stdout or b'error:' in r.stdout:
        raise RuntimeError(f'{name}: exit {r.returncode}, see {log}')
    artifacts = {p.name:file_hash(p) for p in sorted(target.parent.glob(name+'.*'))}
    assert name+'.olean' in artifacts and name+'.olean.private' in artifacts
    info = dict(module=name, source=doc['source'], artifacts=artifacts, elapsed=elapsed)
    status.write_bytes((json.dumps(info, sort_keys=True) + '\n').encode())
    if path.is_file() and file_hash(path) == doc['source']:
        path.unlink()
    print('checked', n, elapsed, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['generate','compile','extract'])
    parser.add_argument('work', type=Path)
    parser.add_argument('--profiles', type=Path)
    parser.add_argument('--lean-bin', type=Path)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--end', type=int, default=N)
    parser.add_argument('--stride', type=int, default=1)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    work = args.work.resolve()
    init(work)
    if args.action == 'generate':
        packets.load_tables((args.profiles or work).resolve())
    for i in range(args.start, args.end, args.stride):
        if args.action == 'generate':
            generate(i, work, work/('search'+EXE))
        elif args.action == 'extract':
            materialize(i, work)
        else:
            compile_one(i, work, args.lean_bin.resolve())


if __name__ == '__main__':
    main()
