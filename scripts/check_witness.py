"""Verify a single finite-cover witness from integer equalities.

No compiler, search code, generated headers or precomputed local masks
are needed. The list of classical forms is read from tables.json.
"""
import argparse
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
R = 2**25
B = 311040
C = R * 3**13
PERIOD = 12*B*C
LIFTS = ((256, 4096), (243, 2187), (5, 125))
REGULAR = json.loads((ROOT / 'verification/tables.json').read_bytes())['regular']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def octa(x):
    return x*(2*x*x + 1)//3


def natural(z):
    return type(z) is int and z >= 0


def triple(v):
    return isinstance(v, list) and len(v) == 3 and all(map(natural, v))


def check_grid(grid):
    require(len(grid) == 5 and all(map(natural, grid)), 'grid coordinates')
    y, z, s, x, e = grid
    require(29*R//16 <= y < 117*R//32 and z < 8*R, 'grid box')
    require(max(s, x, e) < PERIOD and s % 2 == 0 and gcd(s, 15) == 1, 'scale or period')


def check(data):
    check_grid(data['grid'])
    y, z, s, x, e = data['grid']
    w, j, c, h, r = (data[t] for t in ('w', 'J', 'c', 'h', 'r'))
    f, g, b = (data[t] for t in ('f', 'g', 'multipliers'))
    require(all(map(natural, (w, j, c, h, r))), 'nonnegative parameters')
    require(all(map(triple, (f, g, b))), 'triple format')
    require(0 < w and C % w == 0 and z+1 <= j and j+c == y+z, 'shift')
    require(1 <= min(f) and max(f) <= 240 and max(f)*w <= 117*R//32, 'centres')
    require(0 < h and 62208 % h == 0 and g in REGULAR and r < B, 'form or residue')
    require(all(a*t*t == h*d for a, t, d in zip(f, b, g)), 'diagonal substitution')
    d = sum(a**3 for a in f)
    require((c+1)**3 + 2*d*w**3 + 2**29 <= y**3, 'lower corner')
    require((y+1)**3 <= (c+1)**3 + (2*d+6*min(f)**3)*w**3, 'upper corner')
    lhs = j*(6*x*x+1) + 2*j**3*s*s
    rhs = 24*R*e + 6*x*j*j*s + 4*d*w**3*s*s + 2*sum(f)*w + 12*w*r
    require((lhs - rhs) % (12*w*B) == 0, 'cover congruence')
    require(len(data['local']) == 3, 'three primes')
    for (step, modulus), proofs in zip(LIFTS, data['local']):
        values = range(r % step, modulus, step)
        require(len(proofs) == len(values), 'number of lifts')
        for v, xyz in zip(values, proofs):
            require(triple(xyz) and max(xyz) < modulus, 'local vector')
            require(h*sum(a*i*i for a, i in zip(g, xyz)) % modulus == v, 'local residue')
    if 'n' in data:
        n, scale, root, excess = (data[t] for t in ('n', 'scale', 'x', 'e'))
        require(all(map(natural, (n, scale, root, excess))), 'integer instance')
        require(n >= 2**80 and scale >= 2*R and scale & (scale-1) == 0, 'power of two')
        require(4*scale**3 <= n < 32*scale**3, 'scale range')
        step = scale // R
        require([a % PERIOD for a in (step, root, excess)] == [s, x, e], 'periodicity')
        require(2*(y*step)**3 < 3*n <= 2*((y+1)*step)**3, 'Y rounding')
        # z <= (x - cbrt(3n/2)) / step < z+1.
        require(2*(root-(z+1)*step)**3 < 3*n <= 2*(root-z*step)**3, 'Z rounding')
        require(octa(root) == n + 8*scale*excess, 'lifted root')
        u, t = root - j*step, w*step
        require(u > 0 and t > 0, 'positive free term and scale')
        rem = n - octa(u) - 2*sum(octa(a*t) for a in f)
        target, residue = divmod(rem, 4*t)
        require(residue == 0 and target % B == r and target % h == 0,
                'integer ternary target')
        require(0 < target < min(f)**3*t*t, 'positive pair offsets')
        return {'u': u, 't': t, 'M': target, 'centres': [a*t for a in f],
                'regular_coefficients': g, 'regular_target': target//h}
    return {'validated': 'finite cover, one input'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    obj = json.loads(parser.parse_args().path.read_bytes())
    result = check(obj)
    print('PASS 50 modular witnesses and the two corners')
    print(json.dumps(result, indent=2))
