"""Link checked grid ranges, independently replaying each proof module.

The small aggregators contain only imports and applications of Grid.glue.
The public conclusion has the fixed type Grid.Tiles 0 15104.
"""
from __future__ import annotations

import concurrent.futures as futures
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pieces as pc

GROUP = 16
BATCHES = pc.N // GROUP
ROOT = pc.EXT.parents[1]
INDEX = ROOT / 'verification' / 'grid-sources.sha256'


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def ledger():
    rows = {}
    for line in INDEX.read_text('ascii').splitlines():
        digest, path = line.split('  ')
        require(path == pc.title(len(rows)) + '.lean', 'missing or repeated grid source')
        require(len(digest) == 64 and all(c in '0123456789abcdef' for c in digest),
                'invalid grid digest')
        rows[path[:-5]] = digest
    require(len(rows) == pc.N, 'incomplete grid ledger')
    return rows


def inspect_part(work, n, replayed=True):
    name = pc.title(n)
    archive, report = pc.part(n, work)
    meta = json.loads(report.read_bytes())
    covered = (pc.WIDTH*n, pc.WIDTH*(n+1))
    require((meta['start'], meta['end']) == covered, f'coverage mismatch {name}')
    require(meta['module'] == name, f'missing module {name}')
    blob = archive.read_bytes()
    require(pc.digest(blob) == meta['archive'], f'damaged archive {name}')
    require(pc.digest(zlib.decompress(blob)) == meta['source'], f'source mismatch {name}')
    log = work / 'log' / f'{name}.json'
    check = json.loads(log.read_bytes())
    require((check['source'], check['module']) == (meta['source'], name), f'stale log {name}')
    items = {p.name: pc.file_hash(p) for p in (work / 'olean').glob(name + '.*')}
    require(items == check['artifacts'] and name + '.olean.private' in items and
            name + '.olean' in items, f'stale object file {name}')
    if replayed:
        replay = json.loads((work / 'replay' / f'{name}.json').read_bytes())
        require(replay['checked'] == pc.file_hash(log) and replay['module'] == name and
                replay['result'] == 'replaying ' + name, f'stale replay {name}')
    return meta['source']


def run(work, bindir, cmd, cwd):
    flags = (getattr(subprocess, 'CREATE_NO_WINDOW', 0) |
             getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0))
    r = subprocess.run(list(map(str, cmd)), cwd=cwd, env=pc.prepare_environment(work, bindir),
                       creationflags=flags, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    msg = r.stdout.decode('utf8', 'replace').strip()
    require(r.returncode == 0 and 'error:' not in msg and 'warning:' not in msg,
            f'failed ({r.returncode}) {cmd}\n{msg[-3500:]}')
    return msg


def replay(work, bindir, name):
    start = time.monotonic()
    log = work / 'log' / (name + '.json')
    digest = pc.file_hash(log)
    out = run(work, bindir, [bindir / ('leanchecker' + pc.EXE), '-v', name], work / 'olean')
    require(out == 'replaying ' + name and pc.file_hash(log) == digest, f'bad replay {name}')
    info = dict(module=name, checked=digest, elapsed=round(time.monotonic()-start, 3), result=out)
    dest = work / 'replay'
    dest.mkdir(exist_ok=True)
    (dest / (name + '.json')).write_bytes((json.dumps(info, sort_keys=True) + '\n').encode())
    print('REPLAY', name, flush=True)


def compile_range(work, bindir, name, imports, statement, terms, lo, hi):
    require(len(terms) == len(imports) > 0 and 0 <= lo < hi <= 15104, name)
    lines = ['module', *['public import ' + m for m in imports], '',
             'set_option autoImplicit false', 'namespace Octahedral.Grid', '',
             f'public theorem {statement} : Tiles {lo} {hi} :=',
             '  ' + pc.join_terms(terms), '', 'end Octahedral.Grid', '']
    path = work / 'generated' / (name + '.lean')
    path.write_bytes('\n'.join(lines).encode('utf8'))
    dst = work / 'olean' / (name + '.olean')
    cmd = [bindir / ('lean' + pc.EXE), '-j1', '-DElab.async=false', '-R', '.', '-o', dst, path.name]
    run(work, bindir, cmd, path.parent)
    items = {p.name: pc.file_hash(p) for p in dst.parent.glob(name + '.*')}
    log = dict(module=name, source=pc.file_hash(path), artifacts=items, start=lo, end=hi)
    (work / 'log' / (name + '.json')).write_bytes((json.dumps(log, sort_keys=True) + '\n').encode())
    replay(work, bindir, name)


def batch(work, bindir, index):
    require(0 <= index < BATCHES, 'invalid batch')
    a, b = index * GROUP, (index + 1) * GROUP
    compile_range(work, bindir, f'GridBatch{index:03d}', [pc.title(n) for n in range(a, b)],
                  f'batch{index}', [f'piece{n}' for n in range(a, b)], a*pc.WIDTH, b*pc.WIDTH)


def combine(work, bindir, jobs=1):
    require(BATCHES*GROUP*pc.WIDTH == pc.COUNT == 15104, 'wrong dimensions')
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for f in [pool.submit(batch, work, bindir, index) for index in range(BATCHES)]:
            f.result()
    compile_range(work, bindir, 'GridCertificate', [f'GridBatch{i:03d}' for i in range(BATCHES)],
                  'all_tiles', [f'batch{i}' for i in range(BATCHES)], 0, 15104)


def prepare_search(work, bindir, cc=None):
    """Build the untrusted proposal tables and search program."""
    data = work / 'profiles'
    pc.packets.ip.build(ROOT / 'lean' / 'OctahedralLarge.lean', data)
    expected = ROOT / 'verification' / 'independent' / 'construction.json'
    require(json.loads((data / 'construction.json').read_bytes()) == json.loads(expected.read_bytes()),
            'independent profiles differ')
    compiler = cc or (bindir / ('leanc' + pc.EXE))
    args = [compiler, '-std=c11', '-O3', '-fwrapv']
    if 'leanc' in Path(compiler).name:
        args.append('-DSMALL_CRT')
    exe = work / ('search' + pc.EXE)
    args.extend(['-I', data, pc.HERE / 'search.c', '-o', exe])
    run(work, bindir, args, work)
    pc.packets.load_tables(data)
    return exe


def cached(hints, n, digest):
    archive, report = pc.part(n, hints)
    if not archive.exists() or not report.exists():
        return False
    meta = json.loads(report.read_bytes())
    require(meta['source'] == digest and meta['module'] == pc.title(n),
            f'wrong source record for {pc.title(n)}')
    return True


def leaf(n, work, bindir, hints, exe, digest):
    """Only the compressed Lean source and its description may be reused."""
    if not cached(hints, n, digest):
        require(exe is not None, 'search program not built')
        pc.generate(n, hints, exe)
    if hints != work:
        for src, dst in zip(pc.part(n, hints), pc.part(n, work)):
            dst.write_bytes(src.read_bytes())
    archive, report = pc.part(n, work)
    require(json.loads(report.read_bytes())['source'] == digest and
            pc.digest(zlib.decompress(archive.read_bytes())) == digest,
            f'generated source mismatch for {pc.title(n)}')
    pc.compile_one(n, work, bindir)
    replay(work, bindir, pc.title(n))
    require(inspect_part(work, n) == digest, f'check failed at {pc.title(n)}')


def full(work, bindir, jobs=1, hints=None, cc=None):
    """Start in a fresh workspace. Never load cached compiled declarations."""
    require(__debug__ and jobs >= 1, 'enable Python assertions and use at least one worker')
    require(not work.exists(), 'fresh proof directory required')
    index = ledger()
    pc.init(work)
    if hints is None:
        hints = work
    else:
        hints = hints.resolve()
        (hints / 'data').mkdir(parents=True, exist_ok=True)
    ready = all(cached(hints, i, index[pc.title(i)]) for i in range(pc.N))
    exe = None if ready else prepare_search(work, bindir, cc)
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(leaf, n, work, bindir, hints, exe, index[pc.title(n)])
                 for n in range(pc.N)]
        try:
            for f in futures.as_completed(tasks):
                f.result()
        except BaseException:
            for f in tasks:
                f.cancel()
            raise
    combine(work, bindir, jobs)
    print(f'PASS {pc.N} grid pieces and {BATCHES} batches, coverage [0, {pc.COUNT})', flush=True)
