"""Check generated header, independently exploiting invariance under unit squares.
No import from the table builder. Ordinary Python 3.10 or newer.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import re

PARAMS = [(2,12,8),(3,7,5),(5,3,1)]


@lru_cache(None)
def parts(m):
    units={u*u%m for u in range(m) if gcd(u,m)==1}
    mapping=[-1]*m
    orbits={}
    for x in range(m):
        if mapping[x]>=0:
            continue
        orbit=frozenset(x*u%m for u in units)
        for y in orbit:
            assert mapping[y]==-1
            mapping[y]=x
        orbits[x]=orbit
    assert sum(map(len,orbits.values()))==m
    return mapping,orbits


@lru_cache(None)
def sums(coeff,m):
    if not coeff:
        return {0}
    rep,orbits=parts(m)
    # The result of adding a square is invariant under unit squares.
    # One x from each former orbit suffices if every new square is tried.
    prev=sums(coeff[:-1],m)
    classes={rep[(x+y)%m] for x in prev for y in squares(coeff[-1]%m,m)}
    return classes


@lru_cache(None)
def squares(a,m):
    return frozenset(a*i*i%m for i in range(m))


@lru_cache(None)
def complete(coeff,prime,power,digits):
    m=prime**power
    _,grp=parts(m)
    accepted=sums(tuple(sorted(a%m for a in coeff)),m)
    illegal=set().union(*(s for i,s in grp.items() if i not in accepted))
    out=[]
    for k in range(digits+1):
        modulus=prime**k
        bad={v%modulus for v in illegal}
        out.extend(int(a not in bad) for a in range(modulus))
    return bytes(out)


def check(folder,source):
    text=source.read_text('utf8')
    portion=text[text.index('def H3 : Prop :='):].split('(A,B,C) ∈ [',1)[1].split(']',1)[0]
    gs={tuple(int(i) for i in token.split(',')) for token in re.findall(r'\(([\d,]+)\)',portion)}
    assert len(gs)==95
    header=folder/'profiles.h'
    lines=header.read_text('ascii').splitlines()
    records=json.loads((folder/'substitutions.json').read_bytes())
    n=len(records)
    assert lines[0]==f'#define FORMS {n}' and lines[2]=='static const Coeff coeff[FORMS] = {'
    rows=[]
    for line in lines[n+5:-1]:
        assert re.fullmatch(r'\{[\d,]+\},',line)
        rows.append(bytes(map(int,line[1:-2].split(','))))
    assert lines[1]==f'#define PROFILES {len(rows)}'
    assert lines[n+3:n+5]==['};','static const unsigned char outcome[PROFILES][364] = {']
    assert lines[-1]=='};' and len(set(rows))==len(rows)
    assert all(len(x)==364 and max(x)<32 for x in rows) and not any(rows[0])
    encoded=[int.from_bytes(a,'little') for a in rows]
    checks=set()
    used=set()
    for i,(f,pairs) in enumerate(records):
        a,b,c=f
        assert 1<=a<=b<=c<=240 and gcd(*f)==1 and c<=36*a and pairs
        indices=lines[3+i]
        assert re.fullmatch(r'\{\d+,\d+,\d+,\d+,\d+,\{[\d,]+\}\}'+(',' if i<n-1 else ''),indices)
        nums=tuple(map(int,re.findall(r'\d+',indices)))
        assert nums[:5]==(a,b,c,a+b+c,a*a*a+b*b*b+c*c*c) and len(nums)==516
        proposed=nums[5:]
        used.update(proposed)
        key=[]
        for h,g,perm,scale in pairs:
            assert tuple(g) in gs and sorted(perm)==f and len(scale)==3
            assert 1<=h<=648 and 62208%h==0 and min(scale)>0
            coeff=tuple(h*x for x in g)
            assert coeff==tuple(x*u*u for x,u in zip(perm,scale))
            checks.add(coeff)
            two,three,five=(complete(coeff,*t) for t in PARAMS)
            label=int(''.join(map(str,five[:0:-1])),2)
            as_int=int.from_bytes(three,'little')*label
            key.append((two,as_int))
        for d,u in enumerate(proposed):
            accept=0
            for two,one in key:
                if two[d]:
                    accept |= one
            assert encoded[u]==accept,(i,d,u)
    assert used==set(range(len(rows)))
    result=dict(triples=n,forms=len(gs),substitutions=sum(len(t) for _,t in records),
                distinct_scaled_forms=len(checks),profiles=len(rows),entries=511*364*5*n,
                checked_moduli=[p**k for p,k,_ in PARAMS],
                orbits=[len(parts(p**k)[1]) for p,k,_ in PARAMS],
                sha256=sha256(header.read_bytes()).hexdigest())
    print(result)
    (folder/'local-audit.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('ascii'))
    return result


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    check(args.directory,args.source)
