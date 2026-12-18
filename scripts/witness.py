"""Find the paper's finite-cover witness for one large integer or grid input.

The search uses each input directly. It neither reads precomputed masks
nor visits rectangles. It gives a ternary representation problem whose
solvability follows from regularity, without solving that problem.
"""
import argparse
from functools import lru_cache
from itertools import permutations
import json
from math import isqrt
from pathlib import Path

from check_witness import B, R, LIFTS, PERIOD, ROOT, check, check_grid, require


def cube_root(n):
    """Floor cube root, using integer Newton iteration."""
    if n < 0:
        raise ValueError('negative radicand')
    if not n:
        return 0
    u = 1 << ((n.bit_length()+2)//3)
    while True:
        t = (2*u + n//(u*u))//3
        if t >= u:
            return u
        u = t


def normalize(n):
    require(n >= 2**80, 'use an integer at least 2^80')
    scale = 1 << ((n.bit_length()-3)//3)
    unit = scale//R
    ahead = cube_root((3*n-1)//2) + 1
    x = ahead
    m = 1
    while m < 8*scale:
        if (2*x**3+x-3*n) % (2*m):
            x += m
        m *= 2
    e, remainder = divmod(2*x**3+x-3*n, 24*scale)
    require(not remainder, 'power-of-two root')
    point = [(ahead-1)//unit, (x-ahead)//unit, unit % PERIOD, x % PERIOD, e % PERIOD]
    return dict(n=n, scale=scale, x=x, e=e, grid=point)


@lru_cache(maxsize=1)
def forms():
    data = {}
    for stage in (1, 2):
        for f, choices in json.loads((ROOT/'computations'/f'forms{stage}.json').read_bytes()):
            for h, g in choices:
                pair = (h, tuple(g))
                if pair not in data.setdefault(tuple(f), []):
                    data[tuple(f)].append(pair)
    return sorted((sum(x**3 for x in f), sum(f), min(f), f, pairs)
                  for f, pairs in data.items())


def substitution(f, h, g):
    for perm in permutations(f):
        b = [isqrt(h*y//x) for x, y in zip(perm, g)]
        if all(x*z*z == h*y for x, y, z in zip(perm, g, b)):
            return list(perm), b
    raise ValueError('incompatible triple')


@lru_cache(maxsize=256)
def squares(a, m):
    return {a*i*i % m: i for i in range(m//2, -1, -1)}


@lru_cache(maxsize=192)
def first_two(a, b, m):
    table = {}
    for x, i in squares(a, m).items():
        for y, j in squares(b, m).items():
            table.setdefault((x+y) % m, (i, j))
    return table


@lru_cache(maxsize=1024)
def lift_all(coeff, step, m, residue):
    i, j, k = sorted(range(3), key=lambda u: len(squares(coeff[u], m)))
    xy = first_two(coeff[i], coeff[j], m)
    vectors = []
    for t in range(residue, m, step):
        for z, u in squares(coeff[k], m).items():
            v = xy.get((t-z) % m)
            if v is not None:
                entry = [0]*3
                entry[i], entry[j] = v
                entry[k] = u
                vectors.append(entry)
                break
        else:
            return None
    return vectors


def local_test(h, g, r):
    cert = []
    for step, m in LIFTS:
        coords = lift_all(tuple(h*a % m for a in g), step, m, r % step)
        if coords is None:
            return None
        cert.append(coords)
    return cert


def shifts(lo, hi, q, u, numerator):
    """Impose divisibility by 12q on the actual cubic numerator."""
    if lo > hi:
        return
    if q == 1:
        yield from range(lo+(2*u-lo) % 4, hi+1, 4)
        return
    for root in range(3):
        m = 3
        while m <= q:
            root += m*((-numerator(root)//m) % 3)
            m *= 3
        # m is odd and is its own inverse modulo four.
        root += m*((2*u-root)*m % 4)
        yield from range(lo+(root-lo) % (4*m), hi+1, 4*m)


def find(grid, first_b=0):
    check_grid(grid)
    require(0 <= first_b <= 13, "power of three outside range")
    y, z, s, x, e = grid
    for b in [first_b, *(i for i in range(14) if i != first_b)]:
        q = 3**b
        for d in range(26):
            step = R >> d
            w = step*q
            if w >= 2*R:
                continue
            for D, U, a, f, choices in forms():
                right = y**3 - 2**29 - 2*D*w**3
                if right <= 0:
                    break
                left = max(1, (y+1)**3 - (2*D + 6*a**3)*w**3)
                if right < left:
                    continue
                low = max(z+1, y+z+1-cube_root(right))
                high = y+z-cube_root(left-1)
                if low > high:
                    continue
                v = 2**d
                W = step*s

                def numerator(j):
                    return (j*(6*x*x+1) - 6*x*j*j*W + 2*j**3*W**2
                            - 24*v*e - 4*D*q**3*W**2 - 2*U*q)

                for j in shifts((low+step-1)//step, high//step, q, U, numerator):
                    value, leftover = divmod(numerator(j), 12*q)
                    require(not leftover, 'integrality filter')
                    r = value % B
                    for h, g in choices:
                        if r % h:
                            continue
                        vectors = local_test(h, g, r)
                        if vectors is None:
                            continue
                        fixed, mul = substitution(f, h, g)
                        return dict(grid=grid, w=w, J=j*step, c=y+z-j*step, f=fixed,
                                    h=h, g=list(g), multipliers=mul, r=r, local=vectors)
    raise ValueError('uncovered input')


def instance(n, first_b=0):
    context = normalize(n)
    return {**context, **find(context['grid'], first_b)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    t = p.add_mutually_exclusive_group(required=True)
    t.add_argument('--n', type=int, help='decimal integer at least 2^80')
    t.add_argument('--grid', type=int, nargs=5, metavar=('Y', 'Z', 'S', 'X', 'E'))
    p.add_argument('--first-b', type=int, default=0, help='try one exponent of 3 first (0 to 13)')
    p.add_argument('--out', type=Path, help='write a new JSON file for check_witness.py')
    args = p.parse_args()
    data = (instance(args.n, args.first_b) if args.n is not None
            else find(args.grid, args.first_b))
    result = check(data)
    if args.out:
        with args.out.open('x', encoding='ascii', newline='\n') as dest:
            dest.write(json.dumps(data, separators=(',', ':')) + '\n')
        print('Saved', args.out)
    else:
        print(json.dumps(data))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
