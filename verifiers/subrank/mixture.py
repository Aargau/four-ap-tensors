"""Verify the entropy baseline for three pair partitions and the weighted swap relation.

All bounds hold for every integer p above the chosen threshold. Each component
of the mixture has independent uniform digits in its designated pairs. W0 is
the partition function on the full swap relation divided by p^4, with one
factor exp(1.5*u^2) for each of its six digit variables. All logarithms are
natural. The AP-only estimate on missing entries is used in a separate step
to bound the cost of repairing the three component laws.
"""

import argparse
from fractions import Fraction
from math import comb


# A bivariate polynomial is a dictionary (degree in t, degree in h) -> coefficient.
def poly_add(left, right):
    result = left.copy()
    for degree, coefficient in right.items():
        result[degree] = result.get(degree, 0) + coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def poly_scale(poly, factor):
    return {degree: factor * coefficient for degree, coefficient in poly.items() if factor * coefficient}


def poly_shift(poly, t_shift, h_shift):
    return {
        (t_degree + t_shift, h_degree + h_shift): coefficient
        for (t_degree, h_degree), coefficient in poly.items()
    }


def poly_multiply(left, right):
    result = {}
    for (t_left, h_left), a in left.items():
        for (t_right, h_right), b in right.items():
            degree = (t_left + t_right, h_left + h_right)
            result[degree] = result.get(degree, 0) + a * b
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def grid_power_sums(max_degree):
    """Return P_k(t,h) = h * sum_{i=0}^{t/h} (ih)^k by telescoping powers."""
    sums = []
    for k in range(max_degree + 1):
        # Expand (t+h)^(k+1); subtract the known terms to recover (k+1)P_k.
        numerator = {(j, k + 1 - j): Fraction(comb(k + 1, j)) for j in range(k + 2)}
        for j in range(k):
            earlier_sum = poly_shift(sums[j], 0, k - j)
            numerator = poly_add(numerator, poly_scale(earlier_sum, -comb(k + 1, j)))
        sums.append(poly_scale(numerator, Fraction(1, k + 1)))
    return sums


def upper_swap_polynomial():
    """Return num(h) with W0 <= num(h)/(1+h)^4, where h = 1/(p-1)."""
    # For y = (3/2)(x-1/2)^2 in [0,3/8], bound the exponential by
    # 1 + y + y^2/2 + y^3/6 + y^4/22 using a geometric Taylor tail.
    assert 1 / (24 * (1 - Fraction(3, 40))) < Fraction(1, 22)
    envelope = [Fraction(0)] * 9
    for k, coefficient in enumerate([1, 1, Fraction(1, 2), Fraction(1, 6), Fraction(1, 22)]):
        factor = coefficient * Fraction(3, 2)**k
        for j in range(2 * k + 1):
            envelope[j] += factor * comb(2 * k, j) * Fraction(-1, 2)**(2 * k - j)

    # On the lower half 0 <= t <= 1 of the pair-sum range, sum the product
    # of the envelopes at ih and t-ih. Each row has degree at most 17 in t.
    powers = grid_power_sums(51)
    row = {}
    for i, left in enumerate(envelope):
        for j, right in enumerate(envelope):
            for k in range(j + 1):
                coefficient = left * right * comb(j, k) * (-1)**k
                term = poly_shift(powers[i + k], j - k, 0)
                row = poly_add(row, poly_scale(term, coefficient))

    # Reflect about t=1. Count the central row once in the sum of row cubes.
    row_cube = poly_multiply(poly_multiply(row, row), row)
    numerator = {}
    for (t_degree, h_degree), coefficient in row_cube.items():
        for (_, extra_h), power_coefficient in powers[t_degree].items():
            degree = h_degree + extra_h
            numerator[degree] = numerator.get(degree, 0) + 2 * coefficient * power_coefficient
        central_degree = h_degree + 1
        numerator[central_degree] = numerator.get(central_degree, 0) - coefficient
    return numerator


def log_lower(x):
    assert 1 <= x <= 4
    z = (x - 1) / (x + 1)
    return 2 * sum(z**(2 * k + 1) / (2 * k + 1) for k in range(15))


def log_upper(x):
    z = (x - 1) / (x + 1)
    return log_lower(x) + 2 * z**31 / (31 * (1 - z * z))


def mixture_gain(pmin):
    # For independent uniform centered grid digits U,U', put Y=(U+U')^2.
    # Let f(x)=log(1+3x^2), g(x)=(1-x)f(x), I=2*integral(g), n=p-1.
    # Then E_p log(1+3Y)=(n/p)^2 * [2*right_sum(g) + (2/n)*right_sum(f)].
    # Since g vanishes at both endpoints and |g''|<=10, the first right sum
    # exceeds integral(g)-10/(12n^2). The second exceeds integral(f) since
    # f is increasing. Also I<=2*integral(3(1-x)x^2)=1/2. Consequently
    # E_p log(1+3Y)>=I once 2*(integral(f)-I)>=(I+5/3)/n.
    assert pmin >= 1000
    mesh = 512
    nodes = [Fraction(k, mesh) for k in range(mesh)]
    log_values = [log_lower(1 + 3 * x**2) for x in nodes]
    integral_f_lower = sum(log_values) / mesh
    assert integral_f_lower > Fraction(".51")
    assert 2 * (Fraction(".51") - Fraction(".5")) > (Fraction(".5") + Fraction(5, 3)) / (pmin - 1)

    trapezoidal_sum = sum((1 - x) * value for x, value in zip(nodes, log_values)) / mesh
    integral_lower = 2 * trapezoidal_sum - Fraction(5, 3 * mesh**2)
    variance_upper = Fraction(pmin + 1, 12 * (pmin - 1))
    return integral_lower - log_upper(1 + 4 * variance_upper)


def bounds(pmin=2000):
    gain = mixture_gain(pmin)
    h_max = Fraction(1, pmin - 1)
    numerator = upper_swap_polynomial()

    # Bound [num(h)-num(0)*(1+h)^4]/(1+h)^4 on 0 <= h <= h_max.
    constant = numerator[0]
    partition_upper = constant
    for degree, coefficient in numerator.items():
        denominator_coefficient = comb(4, degree) if degree <= 4 else 0
        excess = coefficient - constant * denominator_coefficient
        partition_upper += max(0, excess) * h_max**degree
    assert 1 < partition_upper < 4

    # Before deletion costs, h_joint >= 3 log(p) - 1/2 + gain, while
    # H_swap <= 4 log(p) + log(W0) - 9V. In h_joint-(2H_swap+log p)/3,
    # the term 6V covers the 1/2 since V >= 1/12.
    margin = gain - Fraction(2, 3) * log_upper(partition_upper)
    assert gain > Fraction(".05440570")
    assert partition_upper < Fraction("1.00388285")
    assert margin > Fraction(".05182215")
    if pmin >= 2000:
        assert gain > Fraction(".05465598")
        assert partition_upper < Fraction("1.00312982")
        assert margin > Fraction(".05257270")
    if pmin >= 5000:
        assert gain > Fraction(".05480606")
        assert partition_upper < Fraction("1.00268050")
        assert margin > Fraction(".05302146")
    return gain, partition_upper, margin


def decimal_bound(value, *, upper=False, places=9):
    """Format an outward-rounded rational bound without using floating point."""
    scale = 10**places
    numerator = value.numerator * scale
    denominator = value.denominator
    units = -((-numerator) // denominator) if upper else numerator // denominator
    whole, decimals = divmod(abs(units), scale)
    sign = "-" if units < 0 else ""
    return f"{sign}{whole}.{decimals:0{places}d}"


def main():
    if not __debug__:
        raise SystemExit("Run without -O or -OO so that certificate assertions execute.")
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("pmin", nargs="?", type=int, default=2000,
                        help="lower endpoint of the prime range (default: 2000)")
    args = parser.parse_args()
    if args.pmin < 1000:
        parser.error("the certificate requires pmin >= 1000")
    gain, partition_upper, margin = bounds(args.pmin)
    print(f"p >= {args.pmin}: JS gain >= {decimal_bound(gain)}, "
          f"W0 <= {decimal_bound(partition_upper, upper=True)}, "
          f"slack >= {decimal_bound(margin)} nats")


if __name__ == "__main__":
    main()
