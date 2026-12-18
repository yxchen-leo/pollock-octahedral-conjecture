"""Build and execute the strip checker. Recheck the exact areas by class."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from independent import build


HERE = Path(__file__).resolve().parent
ROWS = set(range(116,234))
CLASSES = sorted({(1+6*x*x)%512 for x in range(512)})
assert len(CLASSES) == 44


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def read_result(p, row):
    lines = p.read_text('ascii').splitlines()
    data = [line.split() for line in lines]
    assert data[0][0]=='row' and len(data[0])==9
    a,y0,y1,tests,passed,stops,max_bucket,bad = map(int,data[0][1:])
    assert (a,y0,y1)==(row,row<<19,(row+1)<<19)
    assert 0 <= stops <= tests-passed and 0 < max_bucket <= 768 and not bad
    assert len(data)==1+len(CLASSES)+13+19
    expected = (y1-y0)*(8<<25)
    for t,n in zip(data[1:45],CLASSES):
        assert t==['area',str(n),str(expected)]
    levels = []
    for i,t in enumerate(data[45:58],6):
        assert t[:2]==['level',str(i)]
        low,nlow,high,nhigh=map(int,t[2:])
        assert 0 <= nlow <= low and 0 <= nhigh <= high
        assert (i<=9 or not low) and (i>=9 or not high)
        levels.append([low,nlow,high,nhigh])
    assert sum(r[0]+r[2] for r in levels)==tests
    assert sum(r[1]+r[3] for r in levels)==passed
    assert levels[0][0]==512*len({x%128 for x in CLASSES})
    for j in range(3):
        assert levels[j+1][0]==4*(levels[j][0]-levels[j][1])
    coarse,ncoarse,high,nhigh=levels[3]
    assert coarse-ncoarse<=high<=4*(coarse-ncoarse)
    for j in range(3,12):
        assert levels[j+1][2]==4*(levels[j][2]-levels[j][3])
    assert levels[-1][2]==levels[-1][3]
    nodes=[]
    for i,t in enumerate(data[58:]):
        assert t[:2]==['node',str(i)]
        ct,recur,prod=map(int,t[2:])
        assert 0 <= recur <= ct and prod>=0 and (i<=13 or prod==0)
        assert ct==(tests if not i else ct)
        if i:
            assert ct<=27*nodes[-1][1]
        nodes.append([ct,recur,prod])
    return dict(row=row,sha256=sha(p),area=expected,classes=len(CLASSES),
                tests=tests,passed=passed,stops=stops,max_bucket=max_bucket,
                levels=levels,nodes=nodes)


def summarize(folder,config):
    records=[read_result(folder/'logs'/f'{i}.txt',i) for i in sorted(ROWS)]
    assert sum(r['area'] for r in records)==(122683392-60817408)*(8<<25)
    def totals(key,n):
        return [[sum(vals) for vals in zip(*(r[key][i] for r in records))] for i in range(n)]
    levels=totals('levels',13)
    nodes=totals('nodes',19)
    result=dict(construction=config['selection'],source_digests=config['source_digests'],
                rows=len(records),classes=CLASSES,
                area_per_class=sum(r['area'] for r in records),
                tests=sum(r['tests'] for r in records),passed=sum(r['passed']for r in records),
                stops=sum(r['stops'] for r in records),max_bucket=max(r['max_bucket'] for r in records),
                levels=levels,nodes=nodes,unresolved=0,
                hashes={str(r['row']):r['sha256'] for r in records})
    (folder/'verified.json').write_bytes((json.dumps(result,indent=2,sort_keys=True)+'\n').encode('ascii'))
    print('All rows verified',result['tests'],result['passed'],sum(x[0] for x in nodes),
          'SHA-256',sha(folder/'verified.json'),flush=True)
    return result


def start(args):
    if not __debug__:
        raise ValueError('Run with Python assertions enabled')
    path=args.directory.resolve()
    path.mkdir(parents=True,exist_ok=True)
    logs=path/'logs'
    logs.mkdir(exist_ok=True)
    program=HERE/'verify_independent.c'
    exe=path/('check.exe' if os.name=='nt' else 'check')
    config=dict(source_digests={f.name:sha(f) for f in [program,HERE/'independent.py',Path(__file__)]},
                selection=build(args.source,path))
    desc=path/'inputs.json'
    if desc.exists():
        assert json.loads(desc.read_bytes())==config
    else:
        assert not any(logs.iterdir())
        desc.write_bytes((json.dumps(config,indent=2)+'\n').encode('ascii'))
    if args.audit:
        return summarize(path,config)
    cmd=[args.cc,'-std=c11','-O3','-Wall','-Wextra','-Werror','-ftrapv']
    if 'leanc' in Path(args.cc).name:
        cmd.append('-DSMALL_CRT')
    subprocess.run(cmd+['-I',str(path),str(program),'-o',str(exe)],check=True)
    exe_sha=sha(exe)
    def worker(i):
        out=logs/f'{i}.txt'
        if out.exists():
            assert args.resume
            return read_result(out,i),0
        now=time.monotonic()
        run=subprocess.run([str(exe),str(i)],capture_output=True,
                           creationflags=0x08004000 if os.name=='nt' else 0)
        if run.returncode or run.stderr:
            (path/f'failure-{i}.txt').write_bytes(run.stdout+run.stderr)
            raise ValueError((i,run.returncode,run.stdout[:110],run.stderr[:120]))
        out.write_bytes(run.stdout.replace(b'\r\n',b'\n'))
        return read_result(out,i),round(time.monotonic()-now,2)
    start_time=time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending={pool.submit(worker,i):i for i in sorted(ROWS)}
        for n,f in enumerate(as_completed(pending),1):
            r,elapsed=f.result()
            print(n,r['row'],r['tests'],r['max_bucket'],elapsed,round(time.monotonic()-start_time,2),
                  flush=True)
    assert sha(exe)==exe_sha
    return summarize(path,config)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path,help='Path to OctahedralLarge.lean')
    parser.add_argument('directory',type=Path,help='Fresh directory for generated files')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--audit',action='store_true')
    parser.add_argument('--resume',action='store_true')
    start(parser.parse_args())
