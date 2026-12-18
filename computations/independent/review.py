"""Rebuild the independent tables, recheck the saved logs and run diagnostics.
For the actual covering proof use --recompute with a new directory.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json

from audit_profiles import check
from probe import test
from run_independent import start,sha,ROWS

CODE=Path(__file__).resolve().parent
ROOT=CODE.parents[1]
SOURCE=ROOT/'lean/OctahedralLarge.lean'
RECORDS=ROOT/'verification/independent'


def compare(directory,name):
    if (directory/name).read_bytes()!=(RECORDS/name).read_bytes():
        raise AssertionError('Output differs for '+name)
    print('Verified',name,sha(directory/name),flush=True)


def read_logs(path):
    lines=(RECORDS/'strips.txt').read_bytes().splitlines(keepends=True)
    n=1+44+13+19
    assert len(lines)==len(ROWS)*n
    (path/'logs').mkdir()
    for k,row in enumerate(sorted(ROWS)):
        selected=lines[n*k:n*(k+1)]
        assert selected[0].startswith(f'row {row} '.encode('ascii'))
        (path/'logs'/f'{row}.txt').write_bytes(b''.join(selected))
    (path/'inputs.json').write_bytes((RECORDS/'inputs.json').read_bytes())


def main():
    if not __debug__:
        raise ValueError('Run with Python assertions enabled')
    parser=argparse.ArgumentParser()
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--no-cc',action='store_true',help='Skip C diagnostics for log-only review')
    parser.add_argument('--recompute',type=Path,help='Recompute all boxes in a fresh directory')
    ns=parser.parse_args()
    if ns.recompute and (ns.no_cc or ns.recompute.exists()):
        raise ValueError('Recomputation needs a compiler and a new output directory')
    with TemporaryDirectory() as tmp:
        directory=ns.recompute.resolve() if ns.recompute else Path(tmp).resolve()
        if not ns.recompute:
            read_logs(directory)
        summary=start(argparse.Namespace(directory=directory,source=SOURCE,
                                        cc=ns.cc,jobs=ns.jobs,resume=False,audit=not ns.recompute))
        assert summary['unresolved']==0 and summary['rows']==118
        for name in ('inputs.json','construction.json','verified.json'):
            compare(directory,name)
        check(directory,SOURCE)
        compare(directory,'local-audit.json')
        if not ns.no_cc:
            test(directory,ns.cc)
            rec=json.loads((RECORDS/'probe.json').read_bytes())
            got=json.loads((directory/'probe.json').read_bytes())
            # The RNG can vary by Python release. Compare the entire record
            # if its case stream is identical, otherwise report the new stream.
            if got['input_digest']==rec['input_digest']:
                compare(directory,'probe.json')
            else:
                print('Checked a different stream of exact integer cases',got,flush=True)
    print('PASS', 'fresh full cover' if ns.recompute else 'saved records only',flush=True)


if __name__=='__main__':
    main()
