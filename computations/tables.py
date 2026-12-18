"""Construct and check local tables by direct square sums at prime powers."""
from functools import cache
from itertools import permutations
from math import isqrt,prod
from pathlib import Path
import json, sys

# Jones and Pall, Acta Math. 70 (1939), Table I, page 190.
def jones_pall():
    t=set()
    def add(a,b,c):
        t.add(tuple(sorted((a,b,c))))
    for r in (1,2,3,4,5,8):add(1,r,r*r)
    for r in (2,3,4,5,6,8,9,12,16,21,24):add(1,1,r);add(1,r,r)
    for r in (3,5):add(1,2,r);add(2,r,2*r)
    for r in (6,8,10,16):add(1,2,r);add(1,r//2,r)
    for r in (4,10):add(1,3,r);add(3,r,3*r)
    for r in (12,18,30,36):add(1,3,r);add(1,r//3,r)
    for r in (12,21,24):add(1,9,r);add(3,r//3,3*r)
    for r in (4,7,8):add(3,3,r);add(3,r,r)
    t.update([
        (1,4,6),(2,3,12),(1,4,24),(1,6,24),
        (1,5,8),(5,8,40),(1,5,40),(1,8,40),
        (1,6,9),(2,3,18),(1,6,16),(3,8,48),
        (1,16,24),(2,3,48),(2,2,3),(2,3,3),
        (2,3,8),(3,8,12),(2,3,9),(2,6,9),
        (2,5,6),(5,6,15),(2,5,15),(2,6,15),
        (1,2,32),(1,4,36),(1,8,24),(1,8,32),(1,16,48),
        (1,24,72),(1,40,120),(1,48,144),(3,8,24),(3,16,48),
        (3,40,120),(5,8,24),(8,9,24),(8,15,24)])
    assert len(t)==102
    return t

@cache
def squares(a,m):
    return frozenset((a*x*x)%m for x in range(m))


@cache
def represented(g,h,m):
    # Residues of h*g over Z/mZ. A shift by x implements addition of x.
    mask=(1<<m)-1
    bits=1
    for a in g:
        sums=0
        for x in squares((h*a)%m,m):
            sums |= bits<<x
        bits=(sums&mask)|(sums>>m)
    assert bits>>m==0
    return bits


@cache
def approved(g,h,p,r):
    # Keep i iff EVERY residue equal to i modulo p^r is represented.
    m={2:4096,3:2187,5:125}[p]
    step=p**r
    assert m%step==0
    all_lifts=(1<<step)-1
    cover=represented(g,h,m)
    for i in range(0,m,step):
        all_lifts &= cover>>i
    return tuple(i for i in range(step) if (all_lifts>>i)&1)

def smooth(n,primes):
    for p in primes:
        while n%p==0:n//=p
    return n==1

def validate(f,h,g,regular):
    assert all(type(x) is int and x>0 for x in [*f,*g,h])
    assert 62208%h==0
    assert tuple(g) in regular and smooth(prod(g),(2,3,5))
    assert h>=1 and smooth(h,(2,3))
    assert len(f)==3 and 1<=f[0]<=f[1]<=f[2]<=240
    assert any(all(a*isqrt((h*b)//a)**2==h*b for a,b in zip(v,g))
               for v in permutations(f))

def cert_matrix(f,opts,j,k,reg):
    cover=[0]*(2**j)
    for h,gg in opts:
        validate(f,h,gg,reg)
        g=tuple(gg)
        five=sum(1<<u for u in approved(g,h,5,1))
        row=sum(five<<(5*u) for u in approved(g,h,3,k))
        for u in approved(g,h,2,j):cover[u]|=row
    return cover

def low(rows,p,k):
    # Index (p^r+s) encodes s mod p^r. An entry must work at every lift.
    a=[0]*p**k+rows
    for r in range(k-1,-1,-1):
        m=p**r
        for s in range(m):
            entry=a[p*m+s]
            for i in range(1,p):entry&=a[p*m+s+i*m]
            a[m+s]=entry
    return a

def compile_exact(dataset,j,k):
    reg=jones_pall()
    head=[f'#define J {j}',f'#define K {k}',f'#define SIZE2 {2**j}',f'#define SIZE3 {3**k}',f'#define NF {len(dataset)}',
          'typedef struct { int D,a,E; int f[3]; unsigned short row[2*SIZE2]; } Form;', 'static const Form form[NF]={']
    index={0:0}
    assert 0<len(dataset)<2000
    for f,opts in dataset:
        assert opts
        ids=[index.setdefault(row,len(index)) for row in low(cert_matrix(f,opts,j,k,reg),2,j)]
        head.append('{%d,%d,%d,{%s},{%s}},'%(sum(x**3 for x in f),min(f),sum(f),','.join(map(str,f)),','.join(map(str,ids))))
    assert len(index)<65536
    head+=['};',f'#define NR {len(index)}','static const unsigned char good[NR][2*SIZE3]={']
    for row in index:
        a=low([(row>>(5*u))&31 for u in range(3**k)],3,k)
        head.append('{'+','.join(map(str,a))+'},')
    head+=['};']
    return '\n'.join(head)+'\n'


def generate(build):
    if not __debug__:
        raise RuntimeError("Run without -O")
    root=Path(__file__).resolve().parent
    build.mkdir(parents=True,exist_ok=True)
    result=[]
    for stage,j,k in [(1,6,4),(2,8,5)]:
        dataset=json.loads((root/f'forms{stage}.json').read_bytes())
        result.extend(tuple(g) for f,options in dataset for h,g in options)
        source=compile_exact(dataset,j,k)
        (build/f'local{stage}.h').write_bytes(source.encode('ascii'))
    return sorted(set(result))


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Usage: python tables.py OUTPUT_DIRECTORY')
    forms=generate(Path(sys.argv[1]))
    print('Distinct regular forms:',len(forms))
