"""Create and verify the release archive of raw first- and second-pass logs."""
import argparse
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from check_records import ROOT, NAMES, method, require


def pack(paths, destination):
    files = {}
    for name, folder in zip(NAMES, paths):
        for i in range(116, 234):
            key = f'{name}-rows/{i}.txt'
            files[key] = folder/key
        key = f'{name}-last.txt'
        files[key] = folder/key
    require(len(files) == 238 and all(x.is_file() for x in files.values()), 'row files')
    destination.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(destination, 'w') as z:
        for path in sorted(files):
            item = ZipInfo(path, (2026, 12, 18, 0, 0, 0))
            item.create_system = 3
            item.external_attr = 0o100644 << 16
            raw = files[path].read_bytes()
            require(b'\r' not in raw and len(raw) <= 2**20, 'unexpected log format')
            z.writestr(item, raw, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(destination) as z:
        require(z.testzip() is None and set(files) == set(z.namelist()), 'bad archive')
        results = [method(p, n, z) for n, p in zip(NAMES, paths)]
        require(results[0] == results[1], 'results differ')
    print('PASS', destination.name, len(files), 'logs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='output of verify_all.py or direct results')
    parser.add_argument('--grouped', type=Path, help='optional separate directory of grouped results')
    parser.add_argument('--out', type=Path, default=ROOT/'build/row-logs.zip')
    a = parser.parse_args()
    pack([a.directory, a.grouped or a.directory], a.out)
