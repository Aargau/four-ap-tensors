"""Exact small-field tests of the norm lift for four-colored 4-AP matchings.

Run with ordinary Python 3: python scripts/check_four_ap_norm.py
The last example works in F_625 over F_25 (dimension four over F_5).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt


class Field:
    def __init__(self, add, mul, neg):
        self.order = len(neg)
        self.add, self.mul, self.neg = add, mul, neg
        self.inv = [None] + [row.index(1) for row in mul[1:]]

    @classmethod
    def prime(cls, p):
        return cls([[(x + y) % p for y in range(p)] for x in range(p)],
                   [[(x * y) % p for y in range(p)] for x in range(p)],
                   [(-x) % p for x in range(p)])

    def quadratic_extension(self):
        q, add, mul = self.order, self.add, self.mul
        squares = {mul[x][x] for x in range(q)}
        g = next(x for x in range(1, q) if x not in squares)
        # Encode x+y*u as x+q*y, where u^2=g.
        coords = [(x, y) for y in range(q) for x in range(q)]
        ext = Field([[add[x][z] + q * add[y][w] for z, w in coords] for x, y in coords],
                    [[add[mul[x][z]][mul[g][mul[y][w]]] + q * add[mul[x][w]][mul[y][z]]
                      for z, w in coords] for x, y in coords],
                    [self.neg[x] + q * self.neg[y] for x, y in coords])
        ext.norm = [add[mul[x][x]][self.neg[mul[g][mul[y][y]]]] for x, y in coords]
        ext.conj = [x + q * self.neg[y] for x, y in coords]
        return ext


def check_lift(p, h):
    F = Field.prime(p)
    if h == 2:
        F = F.quadratic_extension()
    q, add, mul = F.order, F.add, F.mul
    K = F.quadratic_extension()
    squares = {mul[x][x] for x in range(q)}
    all_rows, good = [], set()
    for a, b, c in product(range(q), repeat=3):
        row = tuple(add[a][add[mul[j][b]][mul[(j*j) % p][c]]] for j in range(4))
        all_rows.append(row)
        if add[mul[b][b]][F.neg[mul[4][mul[a][c]]]] not in squares:
            good.add(row)
    assert len(good) == q * (q-1)**2 // 2

    # Base matching: the two scalar rows 0 and (1,-1/3,1/3,3) have no
    # mixed solution of x0-3*x1+3*x2-x3=0. Tensor h copies over F_p.
    third = pow(3, -1, p)
    scales = (1, -third % p, third, 3)
    base = [tuple(mul[scale][sum(e * p**j for j, e in enumerate(bits))] for scale in scales)
            for bits in product((0, 1), repeat=h)]
    columns = lambda rows: [set(col) for col in zip(*rows)]
    assert set(product(*columns(base))) & set(all_rows) == set(base)
    # Test a translation realizing at least the exact average good fraction.
    best = set()
    for shift in all_rows:
        translated = {tuple(add[x][y] for x, y in zip(row, shift)) for row in base}
        retained = translated & good
        if len(retained) > len(best):
            best = retained
    assert len(best) * q**3 >= len(base) * len(good)

    # Independently enumerate every AP in K. For each good norm row there
    # must be exactly two orientations for each of the q+1 starts.
    counts, lifts = Counter(), defaultdict(lambda: defaultdict(list))
    norm, plus = K.norm, K.add
    for a, d in product(range(K.order), repeat=2):
        x1 = plus[a][d]
        x2 = plus[x1][d]
        x3 = plus[x2][d]
        norms = (norm[a], norm[x1], norm[x2], norm[x3])
        if norms in good:
            counts[norms] += 1
            if norms in best:
                slope = K.mul[d][K.inv[a]]
                lifts[norms][slope].append((a, x1, x2, x3))
    assert set(counts) == good and set(counts.values()) == {2 * (q+1)}

    selected = set()
    for row in best:
        orientations = lifts[row]
        z, other = sorted(orientations)
        assert other == K.conj[z]
        forward = {edge[0]: edge for edge in orientations[z]}
        start_at = {edge[1]: edge[0] for edge in forward.values()}
        assert len(forward) == len(start_at) == q+1
        neighbor = {a: start_at[x1] for a, x1, _, _ in orientations[other]}
        assert set(neighbor) == set(neighbor.values()) == set(forward)
        assert all(a != b for a, b in neighbor.items())
        reverse = {b: a for a, b in neighbor.items()}
        blocked, current = set(), set()
        for a in sorted(forward):
            if a not in blocked:
                current.add(forward[a])
                blocked.update((a, neighbor[a], reverse[a]))
        assert 3 * len(current) >= q+1
        selected.update(current)

    vertices = columns(selected)
    assert all(len(col) == len(selected) for col in vertices)
    found = set()
    for a, x1 in product(*vertices[:2]):
        d = plus[x1][K.neg[a]]
        x2 = plus[x1][d]
        x3 = plus[x2][d]
        if x2 in vertices[2] and x3 in vertices[3]:
            found.add((a, x1, x2, x3))
    assert found == selected
    print(f"p={p}, h={h}: {K.order**2} APs, {len(good)} good norm rows, "
          f"{len(best)}/{len(base)} base rows retained, {len(found)} induced edges")


def check_rate():
    # Gamma_{5,4}=min_t (1/t+1+t+t^2+t^3). Its positive critical point
    # is the unique positive root of 3t^4+2t^3+t^2-1, by strict increase.
    lo, hi = Fraction(1, 2), Fraction(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        if 3*mid**4 + 2*mid**3 + mid**2 < 1:
            lo = mid
        else:
            hi = mid
    lower = 5 * (1/hi + 1 + lo + lo**2 + lo**3)
    upper = 5 * (1/lo + 1 + hi + hi**2 + hi**3)
    scale = 10**12
    a = isqrt(lower.numerator * scale**2 // lower.denominator)
    b = isqrt(upper.numerator * scale**2 // upper.denominator) + 1
    assert b == a+1
    print(f"exact norm-rate enclosure: {a}/{scale} < sqrt(5 Gamma_5,4) < {b}/{scale}")


if __name__ == "__main__":
    check_rate()
    for characteristic, degree in [(5, 1), (7, 1), (11, 1), (5, 2)]:
        check_lift(characteristic, degree)
