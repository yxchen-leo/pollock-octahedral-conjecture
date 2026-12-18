"""Recompute the positive four-sum bands, using only Python integers.

Run from the repository root with 'python -B scripts/check_bands.py'.
The Lean proof computes its own numerals. It does not read this program's
output. All intervals below are inclusive. Bit 0 is the low bit.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path


SAVED = Path(__file__).resolve().parents[1] / 'verification' / 'bands.json'
LAYERS = [(300, 18000001), (384, 48000000), (490, 115000000), (641, 176067297)]
BANDS = [
    (8111856, 8164995, 162),
    (8637417, 8712978, 193),
    (12712735, 12855376, 266),
    (21193243, 21975905, 625),
    (65285684, 176067296, 7442),
]


def require(p, what):
    if not p:
        raise ValueError(what)


def p(i):
    num = 2 * i**3 + i
    require(num % 3 == 0, 'Nonintegral term')
    return num // 3


def layer(bits, indices, cap):
    # Each union adds one summand from the same incoming set.
    out = 0
    for i in indices:
        if p(i) < cap:
            out |= bits << p(i)
    return out & ((1 << cap) - 1)


def covers(bits, lo, hi):
    require(lo <= hi, 'Empty request')
    run = (1 << (hi - lo + 1)) - 1
    require(((bits >> lo) & run) == run, f'Gap between {lo} and {hi}')


def extend(lo, hi, a):
    require(2*a*(a+1) <= hi-lo, 'Adjacent translates may leave gaps')
    require(p(a+1)-p(a) == 2*a*(a+1)+1, 'Check the indexing')
    return lo+1, hi+p(a+1)


def verify():
    layers = []
    mask = 1
    for k, (last, cap) in enumerate(LAYERS, 1):
        mask = layer(mask, range(1, last+1), cap)
        layers.append(dict(k=k, last_index=last, cap_exclusive=cap, population=mask.bit_count(),
                           sha256_le=sha256(mask.to_bytes((cap+7)//8, 'little')).hexdigest()))
        print('Layer', k, 'bits set', mask.bit_count(), flush=True)
    # This small check has only eleven shifts. Lean instead invokes its prior
    # five-fold calculation through 2^23 - 1.
    upper = BANDS[0][0]
    low = layer(mask & ((1 << (upper+1))-1), range(1, 12), upper+1)
    covers(low, 14174, upper)
    intervals = []
    for l, u, a in BANDS:
        covers(mask, l, u)
        lower, higher = extend(l, u, a)
        require(lower <= upper + 1 and higher > upper, 'Bad join')
        intervals.append(dict(four=[l, u], a=a, five=[lower, higher]))
        upper = higher
    stop = (1 << 38) + 4
    require(upper >= stop, 'Short of the required endpoint')
    six = extend(14174, stop, 370727)
    seven = extend(*six, 130323942)
    require(seven[1] == 1475643280855662681412611 and seven[1] > 2**80, 'No overlap')
    small = 1
    for _ in range(7):
        small = layer(small, range(1, 30), seven[0])
    covers(small, 251, seven[0]-1)
    require((small >> 250) & 1 == 0 and p(30) > 250, 'Unexpected representation of 250')
    return dict(layers=layers, initial_five=[14174, BANDS[0][0]], bands=intervals,
                five_used=[14174, stop], six=list(six), seven=list(seven),
                final_positive=[251, seven[1]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='Write to a new file in place of the comparison')
    opt = parser.parse_args()
    report = verify()
    if opt.write:
        with opt.write.open('x', encoding='utf8', newline='\n') as f:
            json.dump(report, f, indent=2)
            f.write('\n')
    else:
        require(json.loads(SAVED.read_bytes()) == report, 'Record differs from the computation')
    print('PASS four-sum bands and the finite endpoint', report['seven'][1])


if __name__ == '__main__':
    main()
