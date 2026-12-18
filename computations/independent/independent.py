"""Rebuild a sufficient local test from the list of triples in H3.
Standard Python 3.10+, no previous local tables or geometric records.
All products and all complements here are finite.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json
import re


def triples(src):
    expr = src.read_text('utf8').split('def H3 : Prop :=', 1)[1].split('(A,B,C) ∈ [',1)[1].split(']',1)[0]
    rows = re.findall(r'\((\d+),(\d+),(\d+)\)', expr)
    assert re.sub(r'\s+', '', expr) == ','.join('(' + ','.join(row) + ')' for row in rows)
    gs = tuple(tuple(map(int, row)) for row in rows)
    assert len(set(gs)) == len(gs) == 95
    for g in gs:
        n = prod(g)
        assert n > 0 and tuple(sorted(g)) == g
        for p in 2,3,5:
            while n % p == 0:
                n //= p
        assert n == 1
    return gs


@lru_cache(None)
def divide(n):
    return tuple(n//(x*x) for x in range(1, isqrt(n)+1)
                 if n % (x*x) == 0 and n//(x*x) <= 240)


def proposals(gs, spread, maxscale):
    by_form = {}
    for g in gs:
        for h in range(1,maxscale+1):
            if 62208 % h:
                continue
            for perm in product(*(divide(h*r) for r in g)):
                a,b,c = f = tuple(sorted(perm))
                if c > a*spread or gcd(a,b,c) != 1:
                    continue
                bucket = by_form.setdefault(f, {})
                if any(h%(p*p)==0 and (h//(p*p),g) in bucket for p in [2,3]):
                    continue
                roots = [isqrt((h*r)//y) for r,y in zip(g,perm)]
                assert all(y*x*x==h*r for y,x,r in zip(perm,roots,g))
                bucket[h,g] = perm, tuple(roots)
    return by_form


@lru_cache(None)
def generating_sum(g,mod):
    # Integer product with base 2^32. No digit has more than mod^2
    # contributions, since the first two exponents fix the last.
    assert mod <= 4096
    poly = 1
    for r in g:
        support = set((r*x*x)%mod for x in range(mod))
        v = bytearray(4*mod)
        for y in support:
            v[4*y] = 1
        poly *= int.from_bytes(v,'little')
    # Read out all ordinary coefficients before identifying exponents.
    coeff = poly.to_bytes(12*mod,'little')
    return tuple(a for a in range(mod) if any(
        coeff[4*index:4*index+4] != b'\0'*4 for index in (a,a+mod,a+2*mod)))


@lru_cache(None)
def all_lifts(g,h,p):
    high,bits = {2:(4096,8), 3:(2187,5), 5:(125,1)}[p]
    seen = bytearray(high)
    for s in generating_sum(g,high):
        seen[h*s%high] = 1
    result = []
    for k in range(bits+1):
        step = p**k
        result.append(bytes(int(all(seen[r::step])) for r in range(step)))
    return b''.join(result)


@lru_cache(None)
def criterion(pair):
    h,g = pair
    return tuple(all_lifts(g,h,p) for p in (2,3,5))


def reduce_choices(pairs):
    # An omitted proposal can only make our predicate more restrictive.
    useful = {}
    for item in sorted(pairs):
        profile = tuple(int.from_bytes(u,'little') for u in criterion(item))
        if not all(profile):
            continue
        if any(all(a & b == a for a,b in zip(profile,r)) for r in useful):
            continue
        useful = {r:v for r,v in useful.items() if not all(a & b == b for a,b in zip(profile,r))}
        useful[profile] = item
    return list(useful.values())


def encode(items, rows):
    # Existential choice outside both universal high-digit tests.
    # The same pair must also accept the actual 5-residue.
    columns = [0]*511
    for pair in items:
        two,three,five = criterion(pair)
        assert (len(two),len(three),len(five)) == (511,364,6)
        z = sum(a << i for i,a in enumerate(five[1:]))
        line = int.from_bytes(bytes(z*a for a in three),'little')
        for i,x in enumerate(two):
            if x:
                columns[i] |= line
    return [rows.setdefault(c, len(rows)) for c in columns]


def build(src, directory, spread=36, maxscale=648):
    assert __debug__, 'Run with assertions enabled'
    gs = triples(src)
    proposed = proposals(gs,spread,maxscale)
    choices = {f:reduce_choices(pairs) for f,pairs in proposed.items()}
    sequence = sorted((f for f in choices if choices[f]),
                      key=lambda f:(f[-1]**3*1024//(f[0]**3),f))
    rows = {0:0}
    parts = []
    trace = []
    for f in sequence:
        ids = encode(choices[f], rows)
        a,b,c = f
        parts.append('{%d,%d,%d,%d,%d,{%s}}' %
                     (a,b,c,sum(f),a**3+b**3+c**3,','.join(map(str,ids))))
        trace.append([f,[[h,g,*proposed[f][h,g]] for h,g in choices[f]]])
    assert 0 < len(parts) < 2000 and 0 < len(rows) < 65536
    lines = ['#define FORMS %d'%len(parts), '#define PROFILES %d'%len(rows),
             'static const Coeff coeff[FORMS] = {',',\n'.join(parts),'};',
             'static const unsigned char outcome[PROFILES][364] = {']
    for row,i in rows.items():
        assert i == len(lines)-6
        lines.append('{'+','.join(map(str,row.to_bytes(364,'little')))+'},')
    lines.append('};')
    directory.mkdir(parents=True,exist_ok=True)
    data = ('\n'.join(lines)+'\n').encode('ascii')
    scale_file = (json.dumps(trace,separators=(',',':'))+'\n').encode('ascii')
    (directory/'profiles.h').write_bytes(data)
    (directory/'substitutions.json').write_bytes(scale_file)
    info = dict(regular=len(gs),input_sha256=sha256(src.read_bytes()).hexdigest(),
                scale_max=maxscale,spread_max=spread,proposed=len(proposed),
                forms=len(sequence),chosen_pairs=sum(len(c) for c in choices.values()),
                distinct_pairs=len({p for c in choices.values() for p in c}),
                profiles=len(rows), prime_power_tests=generating_sum.cache_info().misses,
                header_digest=sha256(data).hexdigest(), substitutions_digest=sha256(scale_file).hexdigest())
    print(info,flush=True)
    (directory/'construction.json').write_bytes((json.dumps(info,indent=2)+'\n').encode('ascii'))
    return info


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('source', type=Path)
    p.add_argument('directory', type=Path)
    ns = p.parse_args()
    build(ns.source,ns.directory)
