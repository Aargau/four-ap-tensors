"""Exact certificate for the seven-digit optimizer. Run with Python 3."""

from fractions import Fraction as F
from itertools import accumulate


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def main():
    weights = (100, 99, 85, 71, 63, 66, 100)
    orbits = ("006", "015", "024", "114", "033", "123", "222")
    orbit_counts = dict.fromkeys(orbits, 0)
    digits = [0] * 7
    fourth = [0] * 7
    for a in range(7):
        for b in range(7 - a):
            c = 6 - a - b
            count = weights[a] * weights[b] * weights[c]
            key = "".join(map(str, sorted((a, b, c))))
            orbit_counts[key] += count
            digits[a] += count
            fourth[(4 * (3 * (c + 1) - a)) % 7] += count
    total = sum(digits)
    require(sum(orbit_counts.values()) == sum(fourth) == total, "count mismatch")
    digit_prefixes = accumulate(sorted(digits, reverse=True))
    fourth_prefixes = accumulate(sorted(fourth, reverse=True))
    gaps = [F(x - y, total) for x, y in zip(digit_prefixes, fourth_prefixes)]
    require(gaps[-1] == 0 and min(gaps[:-1]) > F(7, 100), "prefix gap")

    def mean_polynomial(t):
        return sum((j - 2) * t**j for j in range(7))

    lo = F(767806779692, 10**12)
    hi = F(767806779693, 10**12)
    require(mean_polynomial(lo) < 0 < mean_polynomial(hi), "root enclosure")
    z_lo = sum(lo**j for j in range(7))
    z_hi = sum(hi**j for j in range(7))
    digit_deltas = [
        (lo**j / z_hi - F(n, total), hi**j / z_lo - F(n, total))
        for j, n in enumerate(digits)
    ]

    # Twice the linear correction to the mass of each unordered orbit,
    # in the columns corresponding to the independent digit changes.
    indices = (1, 3, 4, 5, 6)
    twice_correction = (
        (0, 0, 0, 0, 6),       # 006
        (0, 0, 0, 6, 0),       # 015
        (-3, 0, 6, 3, 0),      # 024
        (3, 0, 0, -3, 0),      # 114
        (0, 3, 0, 0, 0),       # 033
        (0, 0, 0, 0, 0),       # 123
        (0, -3, -6, -6, -6),   # 222
    )
    for col, digit in enumerate(indices):
        column = [row[col] for row in twice_correction]
        require(sum(column) == 0, "correction must preserve mass")
        for other_digit in indices:
            # Dividing by 2 undoes the scaling and by 3 averages each orbit.
            value = sum(k * orb.count(str(other_digit)) for k, orb in zip(column, orbits))
            require(value == 6 * (digit == other_digit), "incorrect marginal inverse")

    chi_upper = F(0)
    for orb, row in zip(orbits, twice_correction):
        lower = upper = F(0)
        for coefficient, j in zip(row, indices):
            bounds = [coefficient * d / 2 for d in digit_deltas[j]]
            lower += min(bounds)
            upper += max(bounds)
        mass = F(orbit_counts[orb], total)
        require(mass + lower > F(3, 100), "corrected orbit mass too small")
        chi_upper += max(abs(lower), abs(upper))**2 / mass
    require(chi_upper < F(1, 50000), "chi-square upper bound")
    require(F(1, 100000) < F(1, 300)**2, "Pinsker radius")
    require(F(7, 100) - 2 * F(1, 300) > 0, "strict majorization after transport")
    print("p=7: all exact rational inequalities passed")
    print("total product weight:", total)
    print("digit and fourth counts:", digits, fourth)
    print("minimum proper prefix gap:", min(gaps[:-1]))
    print("corrected orbit masses > 3/100; chi-square < 1/50000; TV < 1/300")


if __name__ == "__main__":
    main()
