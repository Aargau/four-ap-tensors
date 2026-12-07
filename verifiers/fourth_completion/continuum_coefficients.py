"""Rational bounds for the centered continuous simplex coupling, for p >= 251.

All successful assertions use fractions of integers. A float bisection only
proposes endpoints which are independently checked by rational arithmetic.
Run directly with Python 3.9+ and assertions enabled.
"""

from fractions import Fraction as F


def moment_bounds(L, h):
    # Integral (u-2/3) (1-h L u)^(-1/h) du over [0,1].
    value, term = -F(1, 6), F(1)
    for k in range(1, 31):
        term *= L * (1 + (k - 1) * h) / k
        value += term * (k - 1) / (3 * (k + 1) * (k + 2))
    # Subsequent term ratios < 1/10 for the unweighted power coefficients.
    assert L * (F(1, 31) + h) < F(1, 10)
    return value, value + term / 9


def L_enclosure(h):
    def approx(x):
        term, value = 1.0, -1 / 6
        for k in range(1, 31):
            term *= x * (1 + (k - 1) * float(h)) / k
            value += term * (k - 1) / (3 * (k + 1) * (k + 2))
        return value

    lo, hi = 2.13, 2.15
    for _ in range(48):
        mid = (lo + hi) / 2
        if approx(mid) < 0:
            lo = mid
        else:
            hi = mid
    scale = 10**8
    base = int(lo * scale)
    lower, upper = F(base - 1, scale), F(base + 2, scale)
    assert moment_bounds(lower, h)[1] < 0 < moment_bounds(upper, h)[0]
    return lower, upper


def mprime_coefficients(L, h, upper):
    # m(1/2) by the binomial series. At h=0 this is the exponential series.
    total, term = F(1), F(1)
    for k in range(1, 31):
        term *= L * (1 + (k - 1) * h) / (2 * k)
        total += term
    assert L * (F(1, 31) + h) / 2 < F(1, 10)
    if upper:
        total += term / 9
    r = L / (1 - L * h / 2)
    b = [total * r]
    for j in range(1, 21):
        b.append(b[-1] * r * (1 + j * h) / j)
    # The Taylor coefficients decrease for j >= 20.
    assert r * (F(1, 21) + h) < 1
    return b


def coefficient_box(Llo, Lhi, hlo, hhi):
    lower = mprime_coefficients(Llo, hlo, False)
    upper = mprime_coefficients(Lhi, hhi, True)
    # For j >= 20, backwards iteration beginning at arbitrarily large
    # truncation preserves [-1e-9,1e-9] and contracts by <= 22/40 = 0.55 < 1.
    assert upper[20] < F(3, 10**11)
    tail = F(1, 10**9)
    assert (upper[20] + F(21, 2) * tail) / 19 < tail
    low, high = [F(0)] * 21, [F(0)] * 21
    low[20], high[20] = -tail, tail
    for j in range(19, 1, -1):
        den = j + 1 + 2 * (-1)**j
        low[j] = (lower[j] - (j + 1) * high[j + 1] / 2) / den
        high[j] = (upper[j] - (j + 1) * low[j + 1] / 2) / den
    low[1] = high[1] = -F(9, 5)
    assert low[2] <= upper[1] - 12 and lower[1] - 12 <= high[2]
    low[0] = (lower[0] - 6 - low[1] / 2) / 3
    high[0] = (upper[0] - 6 - high[1] / 2) / 3
    limit = sum(max(abs(low[j]), abs(high[j])) / 2**j for j in range(8, 20))
    limit += 2 * tail / 2**20
    assert limit < F(4, 100000)
    return low[:8], high[:8]


def verify():
    grid = [F(i, 64 * 252) for i in range(65)]
    brackets = [L_enclosure(h) for h in grid]
    # The positive terms k >= 2 in the moment equation increase in L and h,
    # so the unique L at the root decreases as h increases.
    boxes = [coefficient_box(brackets[i + 1][0], brackets[i][1], grid[i], grid[i + 1])
             for i in range(len(grid) - 1)]
    ranges = [("0.3903", "0.3983"), ("-1.8", "-1.8"), ("1.5217", "1.5291"),
              ("4.5975", "4.6824"), ("0.6052", "0.6239"), ("0.5406", "0.5697"),
              ("0.0799", "0.0860"), ("0.0402", "0.0446")]
    for j, (left, right) in enumerate(ranges):
        assert all(F(left) <= low[j] <= high[j] <= F(right) for low, high in boxes)
    print("Verified 64 rational boxes on 0 <= h <= 1/252.")
    print("Centered coefficients a_0 through a_7:", ranges)
    print("Uniform remainder on [-1/2,1/2] is at most 0.00004.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    verify()
