from fractions import Fraction
from itertools import combinations
import sys

from sympy import Matrix, isprime, primerange

from math import comb


def coefficient_row(p, a, b, c, e, inverses):
    # Coefficients of (1+a*z)^c (1+b*z)^e within the surviving index band.
    low, high = max(0, c + e - p + 1), min(p - 1, c + e)
    value = comb(c, low) * pow(a - b, low, p) % p
    assert value, (p, a, b, c, e, low, "lower endpoint")
    previous = 0  # At low>0 its multiplier is 0 mod p; at low=0 it is f[-1].
    for k in range(low, high + 1):
        yield k, value
        if k < high:
            linear = a*c + b*e - (a + b)*k
            back = a*b*(c + e - k + 1)
            previous, value = value, (linear*value + back*previous)*inverses[k+1] % p


def support(p):
    n = p - 1
    inverses = [0] + [pow(j, -1, p) for j in range(1, p)]
    # With X=x and Y=x+d the other two forms are 2Y-X and 3Y-2X.
    a, b = -inverses[2] % p, -2 * inverses[3] % p
    for c in range(p):
        for e in range(p):
            for k, value in coefficient_row(p, a, b, c, e, inverses):
                if value:
                    yield n-k, n-c-e+k, c, e


def certify(p):
    if p < 5 or not isprime(p):
        raise ValueError("expected a prime at least five")
    leg_pairs = list(combinations(range(4), 2))
    fibers = [[0] * (p*p) for _ in leg_pairs]
    digits = [[0] * p for _ in range(4)]
    for row in support(p):
        for leg, digit in enumerate(row):
            digits[leg][digit] += 1
        for counts, (i, j) in zip(fibers, leg_pairs):
            counts[row[i]*p + row[j]] += 1

    # For potential u, blocks[i]*u is the vector of unnormalized marginal
    # sums on leg i when each support point x has weight sum_j u[x_j].
    blocks = [Matrix.diag(*counts) for counts in digits]
    for counts, (i, j) in zip(fibers, leg_pairs):
        joint = Matrix(p, p, counts)
        blocks[i] += joint
        blocks[j] += joint.T
    pair_count = max(sum(size * size for size in counts) for counts in fibers)

    # The common centered linear potential sums to zero on each slice point,
    # allowing the last potential entry to be fixed at zero.
    reduced = sum(blocks, Matrix.zeros(p))[:-1, :-1].to_DM()
    rhs = Matrix([4] * (p-1)).to_DM()
    numerator, denominator = reduced.solve_den(rhs, method="rref")
    u = [int(v) for v in numerator.to_Matrix()] + [0]
    denominator = int(denominator)
    if denominator < 0:
        denominator = -denominator
        u = [-v for v in u]

    target = Matrix([denominator] * p)
    if denominator <= 0 or any(block * Matrix(u) != target for block in blocks):
        raise ArithmeticError(f"p={p}: the four marginal identities did not verify")
    norm = 0
    for row in support(p):
        weight = sum(u[t] for t in row)
        if weight < 0:
            raise ArithmeticError(f"p={p}: negative weight at {row}")
        norm += weight * weight
    if norm != 4 * denominator * sum(u):
        raise ArithmeticError(f"p={p}: collision identity did not verify")

    collision = Fraction(norm, (p * denominator)**2)
    short = p * pair_count**2 * collision**3
    long = p * ((p+1)//2)**2 * collision
    coarse = p * ((p**4+p**2)//2)**2 * collision**3
    if short > 1 or long > 1:
        raise ArithmeticError(f"p={p}: insufficient entropy certificate")
    print(f"p={p} support={sum(digits[0])} R={pair_count} "
          f"short={float(short):.9f} long={float(long):.9f} "
          f"full_slice={float(coarse):.9f} PASS", flush=True)


if __name__ == "__main__":
    for prime in map(int, sys.argv[1:] or primerange(5, 102)):
        certify(prime)
