"""Independently account for the rows, subdivisions, lifts and final output.

This checks the published record. It does not replace recomputation of a
covered cell. Pass the optional row archive to check each raw row log too.
"""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'verification'
NAMES = ('direct', 'grouped')


def require(b, why):
    if not b:
        raise SystemExit('FAIL ' + str(why))


def read(p):
    return json.loads(p.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def classes(bits):
    m = 2 ** (bits + 1)
    return sorted({(1 + 6 * i**2) % m for i in range(m)})


def account(levels, start, end):
    seen = start
    for visited, done, limited in levels:
        require(visited == seen and 0 <= done <= seen and 0 <= limited <= seen - done,
                (levels, start))
        seen = 4 * (visited - done)
    require(seen == 4 * end, (seen, end))


def read_log(raw, report, bits, last):
    q = raw.decode('ascii').splitlines()
    require(digest(raw) == report['log_sha256'], 'row log hash')
    allowed = classes(bits)
    require(q[0] == 'A ' + ' '.join(map(str, allowed)), 'derivative list')
    info, = [s.split() for s in q if s.startswith('S ')]
    require(list(map(int, info[1:4])) ==
            [report['index'], report['nodes'], report['unresolved']], 'row totals')
    require([list(map(int, x.split('/'))) for x in info[4:]] == report['levels'],
            'subdivision counts')
    require([int(s.split()[1]) for s in q if s.startswith('K ')] ==
            list(range((18 if last else 14) + 1)), 'trit depths')
    tree = [list(map(int, s.split()[1:])) for s in q if s.startswith('K ')]
    require(all(len(row) == 4 and min(row) >= 0 for row in tree), 'tree counts')
    require(sum(row[1] for row in tree) <= report['nodes'], 'total work')
    require(all(s.startswith(('A ', 'U ', 'S ', 'K ')) for s in q), 'unknown record')
    pending = []
    for s in q:
        if not s.startswith('U '):
            continue
        l, y, z, mask = map(int, s.split()[1:])
        require(not last and l == 9 and 0 < mask < 2**len(allowed), 'unresolved mask')
        for i, val in enumerate(allowed):
            if mask & (1 << i):
                pending.append([l, y, z, val])
    return pending


def method(base, name, archive):
    data = read(base / (name + '.json'))
    require(data['method'] == name and data['initial'] == 724992, name)
    require(data['stage1'][:3] == [10, 24, 9] and data['stage2'][:3] == [13, 25, 17],
            'pass bounds')
    caps = ([9000, 120000], [48601, 540001, 6]) if name == 'direct' else (
        [333, 4444], [1800, 20000, 6])
    require((data['stage1'][3:], data['stage2'][3:]) == caps, 'work caps')
    rows = data['rows']
    require([r['index'] for r in rows] == list(range(116, 234)), 'first pass rows')
    require(len(classes(6)) == 12 and len(classes(8)) == 44, 'image sizes')
    raw = (base / (name + '-residuals.txt')).read_bytes()
    require(data['residuals_sha256'] == digest(raw), 'pending list hash')
    pending = [list(map(int, l.split())) for l in raw.splitlines()]
    require(len(pending) == len(set(map(tuple, pending))) == data['unresolved'], 'uniqueness')
    c = classes(6)
    after = 0
    for l, y, z, a in pending:
        require(l == 9 and y % 65536 == z % 65536 == 0 and a in c, 'level nine grid')
        require(116 <= y // 524288 < 234 and 0 <= z < 2**28, 'geometry')
        lifts = [t for t in classes(8) if t % 128 == a]
        require(lifts, 'missing lift')
        after += len(lifts)
    require(after == data['lifted'], 'lift count')
    complete = []
    for row in rows:
        i = row['index']
        require(len(row['levels']) == 4 and row['nodes'] > 0, i)
        account(row['levels'], 512 * len(c), row['unresolved'])
        subset = [x for x in pending if x[1] // 524288 == i]
        require(len(subset) == row['unresolved'], i)
        complete += subset
        if archive is not None:
            content = archive.read(f'{name}-rows/{i}.txt')
            require(read_log(content, row, 6, False) == subset, 'row mask mismatch')
    require(complete == pending, 'row order')
    totals = [[sum(row['levels'][i][k] for row in rows) for k in range(3)] for i in range(4)]
    require(data['levels'] == totals, 'first pass levels')
    last = data['final']
    require(last['index'] == len(pending) and last['unresolved'] == 0, 'second pass')
    require(len(last['levels']) == 12 and last['levels'][:3] == [[0, 0, 0]] * 3,
            'second pass levels')
    account(last['levels'][3:], after, 0)
    txt = (base / (name+'-last.txt')).read_bytes()
    require(not read_log(txt, last, 8, True), 'last output')
    if archive is not None:
        require(archive.read(name+'-last.txt') == txt, 'second pass raw bytes')
    aggregate = [v[:2] for v in totals + last['levels'][3:]]
    print(name, 'rows', len(rows), 'pending', len(pending), 'lifts', after, 'final 0')
    return raw, [[v[:2] for v in row['levels']] for row in rows], aggregate


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data', type=Path, default=DATA)
    p.add_argument('--archive', type=Path, help='optional checked row-logs.zip release file')
    arg = p.parse_args()
    archive = ZipFile(arg.archive) if arg.archive else None
    try:
        if archive:
            expected = [f'{v}-rows/{i}.txt' for v in NAMES for i in range(116, 234)]
            expected += [v+'-last.txt' for v in NAMES]
            require(sorted(archive.namelist()) == sorted(expected), 'archive contents')
            require(all(f.file_size <= 2**20 for f in archive.infolist()), 'log size')
            require(not archive.testzip(), 'archive CRC')
        first, second = [method(arg.data, v, archive) for v in NAMES]
        require(first == second, 'the two traversals disagree')
        require(first[2] == [[724992, 551912], [692320, 509033], [733148, 617907],
                             [460964, 458935], [4576, 4542], [136, 131], [20, 15],
                             [20, 16], [16, 11], [20, 16], [16, 14], [8, 8], [0, 0]],
                'published table')
        print('PASS row counts, pending classes, lifts, final coverage accounting')
        if archive:
            print('PASS raw row files, masks, hashes and final logs')
    finally:
        if archive:
            archive.close()


if __name__ == '__main__':
    main()
