"""Substitute integers into the congruence of H3 and compare C predictions.
These tests are additional diagnostics only. They are not the covering proof.
"""
import argparse
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import os
import random
import re
import subprocess


def test(folder,cc,rounds=32):
    seed=331005
    rng=random.Random(seed)
    forms=json.loads((folder/'substitutions.json').read_bytes())
    lines=(folder/'profiles.h').read_text('ascii').splitlines()
    idx=[list(map(int,re.findall(r'\d+',t)))[5:]for t in lines[3:3+len(forms)]]
    rows=[list(map(int,re.findall(r'\d+',t)))for t in lines[len(forms)+5:-1]]
    source=Path(__file__).with_name('probe.c')
    exe=folder/('probe.exe' if os.name=='nt' else 'probe')
    cmd=[cc,'-Wall','-Wextra','-Werror','-std=c11','-O2','-ftrapv','-I',str(folder)]
    if 'leanc' in Path(cc).name:cmd.append('-DSMALL_CRT')
    subprocess.run(cmd+[str(source),'-o',str(exe)],check=True)
    always2=next(i for i,(f,_)in enumerate(forms) if f==[2,3,3])
    tests=[]
    expect=[]
    matched_triples=set()
    signs=set()
    states=set()
    R=1<<25
    for b in range(14):
        for d in range(26):
            for mu in range(6):
                for attempt in range(rounds):
                    fi=rng.randrange(len(forms))
                    if attempt%2==0:fi=rng.randrange(80)
                    if attempt==0:fi=always2
                    f=forms[fi][0]
                    j=rng.randrange(1,3*(1<<d)+1)*4+2*(sum(f)%2)
                    q=3**b
                    w=(R>>d)*q
                    J=(R>>d)*j
                    X=rng.randrange(1<<68)
                    s=2*rng.randrange(1,1<<65)
                    while gcd(s,15)!=1:s+=2
                    S=R*s
                    # Original numerator of H3 before subtracting 24*R*E.
                    acc=J*(6*X*X+1)+2*J**3*s**2 - 6*X*J**2*s
                    acc-=4*sum((u*w)**3 for u in f)*s**2 +2*w*sum(f)
                    div=gcd(24*R,12*w)
                    assert not acc%div and 12*w//div==q
                    e0=(acc//div)*pow((24*R)//div,-1,q)%q
                    E=e0+q*rng.randrange(1<<44)
                    M,missing=divmod(acc-24*R*E,12*w)
                    assert missing==0
                    bits=(6,8)[attempt%2]
                    A=(6*X*X+1)%(2<<bits)
                    k=b+mu
                    sign3=1 if S%3==1 else -1
                    t=(sign3*S-1)//3
                    sign5=1 if S%5<3 else -1
                    fifth=(sign5*S%5-1)+2*(sign5*X%5)+10*(E%5)
                    tests.append((fi,b,d,j,k,bits,A,t%3**k,(sign3*X)%3**k,E%3**k,fifth))
                    modulus=2**min(bits,d+1,27-d)
                    row=idx[fi][modulus-1+M%modulus]
                    if not row:
                        expect.append('skip')
                        continue
                    signs.add((sign3,sign5))
                    states.add(fifth)
                    matched_triples.add((b,d,mu))
                    value=M%3**mu
                    gave=rows[row][(3**mu-1)//2+value]
                    expect.append(f'{row} {value} {M%5} {gave} {(gave>>(M%5))&1}')
    stdin=''.join(' '.join(map(str,r))+'\n' for r in tests).encode('ascii')
    run=subprocess.run([str(exe)],input=stdin,capture_output=True)
    actual=run.stdout.decode('ascii').splitlines()
    if run.returncode:
        raise AssertionError((run.returncode,len(actual),actual[-3:],run.stderr[:100]))
    assert len(actual)==len(expect)
    for i,(u,v)in enumerate(zip(actual,expect)):
        assert u==v,(i,tests[i],u,v)
    record=dict(tests=len(actual),seed=seed,rounds=rounds,active=len(actual)-actual.count('skip'),
                retained_states_at_five=len(states),sign_pairs=len(signs),
                expansion_indices=len(matched_triples),total_indices=14*26*6,
                input_digest=sha256(stdin).hexdigest(),
                output_digest=sha256(('\n'.join(actual)+'\n').encode('ascii')).hexdigest())
    print(record,flush=True)
    assert len(signs)==4 and len(states)==50 and len(matched_triples)==14*26*6
    (folder/'probe.json').write_bytes((json.dumps(record,indent=2)+'\n').encode('ascii'))


if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    parser.add_argument('--cc',default='cc')
    args=parser.parse_args()
    test(args.directory.resolve(),args.cc)
