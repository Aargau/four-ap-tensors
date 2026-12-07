"""Rigorous upper bound for the entropy of the permutation-symmetric triangle density.

Input coefficient bounds are the output of the companion coefficient certificate.
All logarithms in this checker are natural. Only the Python standard library is used.
Includes the [0, 1] domain clamp on potential(u) so outward-rounded cell endpoints
never evaluate the Taylor polynomial outside its certified [-1/2, 1/2] domain.
"""
from decimal import Decimal, Context, ROUND_CEILING, ROUND_FLOOR
import sys

down = Context(prec=32, rounding=ROUND_FLOOR)
up = Context(prec=32, rounding=ROUND_CEILING)
dz = Decimal(0)
one = Decimal(1)


class I:
    def __init__(self, low, high=None):
        self.lo = Decimal(low)
        self.hi = self.lo if high is None else Decimal(high)

    def __add__(self, other):
        other = box(other)
        return I(down.add(self.lo, other.lo), up.add(self.hi, other.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + -box(other)

    def __rsub__(self, other):
        return box(other) + -self

    def __mul__(self, other):
        other = box(other)
        ends = ((self.lo, other.lo), (self.lo, other.hi),
                (self.hi, other.lo), (self.hi, other.hi))
        return I(min(down.multiply(a, b) for a, b in ends),
                 max(up.multiply(a, b) for a, b in ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        assert other.lo > 0
        return self * I(down.divide(one, other.hi), up.divide(one, other.lo))


def box(x):
    return x if isinstance(x, I) else I(x)


# Uniform for n=p-1 >= 250, in powers of w=u-1/2. Values have been
# widened from the parameter subdivision; all constants are exact decimals.
COEF = [I(".3903", ".3983"), I("-1.8"), I("1.5217", "1.5291"),
        I("4.5975", "4.6824"), I(".6052", ".6239"),
        I(".5406", ".5697"), I(".0799", ".0860"), I(".0402", ".0446")]
TAIL = I("-.00004", ".00004")
F1 = I(".2835", ".2844")


def potential(u):
    # Mathematically u = 1-x, 1-y, 1-z all lie in [0, 1] on the true chamber;
    # intersect outward-rounded intervals with [0, 1] so |w| <= 1/2 holds strictly.
    assert u.hi >= dz and u.lo <= one
    u = I(max(u.lo, dz), min(u.hi, one))
    w = u - I(".5")
    v = COEF[-1]
    for a in reversed(COEF[:-1]):
        v = v * w + a
    return v + TAIL


def enclose_mass(r, s):
    # Symmetry chamber x>=y>=z.  t = 1-x, r = t(1+s), s = y/t.
    # The Jacobian is t/(1+s); cancellation at the x=1 vertex leaves
    # a finite mass density everywhere on our integration rectangle.
    t = r / (1 + s)
    x = 1 - t
    y = t * s
    z = t * (1 - s)
    # Exact constraints in this chamber improve the interval arithmetic.
    x = I(max(x.lo, down.divide(one, Decimal(3))), x.hi)
    y = I(y.lo, min(y.hi, Decimal(".5")))
    z = I(z.lo, min(z.hi, up.divide(one, Decimal(3))))
    a, b = 1 - y, 1 - z
    # t*yz/(1-x)^3 = s(1-s).  s(1-s) decreases on [1/2,1].
    s1 = I(s.hi) * (1 - I(s.hi))
    s0 = I(s.lo) * (1 - I(s.lo))
    first = I(s1.lo, s0.hi)
    second = t * x * z / (a * a * a)
    third = t * x * y / (b * b * b)
    mass = F1 * (6 * (first + second + third)
                 + t * (potential(t) + potential(a) + potential(b))) / (1 + s)
    return I(max(mass.lo, dz), mass.hi)


def ln_upper(x):
    # Decimal.ln is within < 1 ulp; one next_plus encloses the exact logarithm from above
    # (and independent 40-digit mpmath.iv binary intervals reproduce the bound to 28 digits).
    assert x > 0
    return up.next_plus(up.ln(x))


def xlog_upper(x, b):
    if x == 0:
        return dz
    return up.multiply(x, ln_upper(up.multiply(b, x)))


def verify(n):
    positive = min(potential(I((I(i) / n).lo, (I(i + 1) / n).hi)).lo
                   for i in range(n))
    assert positive > 0, ("positive potential lower bound", positive)
    # r covers [0,1]. s covers [1/2,1]. Both meshes use n intervals.
    unit = [I(j) / n for j in range(n + 1)]
    s_nodes = [(1 + v) / 2 for v in unit]
    total = dz
    for i in range(n):
        r = I(unit[i].lo, unit[i + 1].hi)
        # Average of log(r_hi/r) on the cell.  The log singularity at zero
        # integrates exactly; log(r_hi/r)>=0 allows replacement of M by M_hi.
        corr = (one if i == 0 else
                up.add(one, up.multiply(Decimal(i),
                                        ln_upper(up.divide(Decimal(i), Decimal(i + 1))))))
        for j in range(n):
            s = I(s_nodes[j].lo, s_nodes[j + 1].hi)
            m = enclose_mass(r, s)
            b = ((1 + I(s.hi)) * (1 + I(s.hi)) / (2 * unit[i + 1])).hi
            # q/2 = M(1+s)^2/(2r). Convexity of v log(bv) gives the max
            # at an interval endpoint, including v=0 by continuity.
            top = max(xlog_upper(m.lo, b), xlog_upper(m.hi, b))
            total = up.add(total, up.add(top, up.multiply(m.hi, corr)))
    # 6 permutations * rectangle cell area 1/(2n^2).
    bound = up.divide(up.multiply(Decimal(3), total), Decimal(n * n))
    return positive, bound


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    n = int(sys.argv[1]) if len(sys.argv) >= 2 else 96
    lower, upper = verify(n)
    print(f"mesh {n} by {n}, G >= {lower}, joint KL (nats) <= {upper}", flush=True)
    assert upper < Decimal(".166")
