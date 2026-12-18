"""Small exceptions and exact integer endpoints for positive summands."""
from math import isqrt
import json


def P(i):
    return (2*i**3 + i)//3


def small(positive):
    limit = 16384
    terms = []
    i = int(positive)
    while P(i)-int(positive) < limit:
        terms.append(P(i)-int(positive))
        i += 1
    possible = 1
    lower = {}
    for k in range(1, 8):
        sums = 0
        for term in terms:
            sums |= possible << term
        possible = sums & ((1 << limit)-1)
        if k >= 5:
            missing = [n for n in range(limit) if not (possible >> n) & 1]
            lower[k] = (len(missing), max(missing, default=-1))
    return lower, missing


def check():
    ordinary, gaps0 = small(False)
    plus, gaps1 = small(True)
    assert ordinary == {5: (180, 11579), 6: (12, 309), 7: (0, -1)}
    assert plus == {5: (519, 14168), 6: (147, 1502), 7: (79, 243)}
    assert not gaps0 and 243 in gaps1
    upper = 2**38-1
    shifts = []
    for lower in (14169, 1503):
        a = (isqrt(1 + 2*(upper-lower))-1)//2
        assert 2*a*(a+1) <= upper-lower < 2*(a+1)*(a+2)
        assert P(a+1)-P(a) == 2*a*(a+1)+1
        upper += P(a+1)-1
        shifts.append([lower, a, upper])
    threshold = 4*2**78
    assert upper + 7 >= threshold - 1
    exceptions = list(range(1, 7)) + [n+7 for n in gaps1]
    assert len(exceptions) == 85 and max(exceptions) == 250
    # Check the list again by direct unshifted convolution with positive terms.
    cover = {0}
    for k in range(7):
        cover = {n+P(i) for n in cover for i in range(1, 8) if n+P(i) <= 250}
    assert P(8) > 250 and list(sorted(set(range(1, 251))-cover)) == exceptions
    return dict(small_nonnegative=ordinary, small_shifted=plus,
                shifted_interval_extensions=shifts,
                seven_positive_through=upper+7, large_range_from=threshold,
                positive_exceptions_through_250=exceptions)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    print(json.dumps(check(), indent=2))
