"""Deterministic examples and negative tests, separate from the full proof."""
from copy import deepcopy
import json
from random import Random

from check_witness import PERIOD, R, ROOT, check, require
from witness import instance, find


def main():
    seed = 1250282349
    rng = Random(seed)
    used = set()
    count = scaled = 0

    def test(d):
        nonlocal count, scaled
        check(d)
        count += 1
        scaled += int(d['h'] > 1)
        used.add(tuple(d['g']))

    threshold = 2**80
    saved = json.loads((ROOT/'verification/threshold.json').read_bytes())
    require(saved == instance(threshold), 'stored example differs')
    for n in [threshold, threshold+1, 2**83-1, 2**83, 10**300, 10**300+1, 2**1000-1]:
        test(instance(n))
    for y in [R*29//16, 117*R//32-1]:
        for z in [0, 8*R-1]:
            for s in [2, PERIOD-2]:
                for x in [0, PERIOD-1]:
                    for e in [0, PERIOD-1]:
                        test(find([y, z, s, x, e]))
    for _ in range(1000):
        bits = rng.randrange(81, 521)
        n = rng.randrange(1 << (bits-1), 1 << bits)
        test(instance(n))
    for _ in range(1000):
        s = 2*rng.randrange(1, PERIOD//2)
        while s % 3 == 0 or s % 5 == 0:
            s += 2
        test(find([rng.randrange(29*R//16, 117*R//32), rng.randrange(8*R), s,
                   rng.randrange(PERIOD), rng.randrange(PERIOD)]))
    # Exercise every allowed exponent, including the high-precision filter.
    for b in range(14):
        obj = instance(threshold, b)
        require(obj['w'] % 3**b == 0 and obj['w'] % 3**(b+1), 'requested power of 3')
        test(obj)
    print('PASS', count, 'cases including all 14 exponents,', scaled, 'scaled cases,',
          len(used), 'different regular forms.')
    for key in ['n', 'x', 'e', 'r', 'h', 'w', 'J', 'c', 'multipliers', 'local']:
        bad = deepcopy(saved)
        if key == 'local':
            bad[key][1].pop()
        elif key == 'multipliers':
            bad[key][1] += 1
        else:
            bad[key] += 1
        try:
            check(bad)
        except ValueError:
            continue
        raise ValueError('invalid example accepted after changing ' + key)
    print('PASS 10 changed certificates rejected.')


if __name__ == '__main__':
    main()
