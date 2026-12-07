"""Certify positive fourth-completion entropy slack, using only Python's stdlib.

Run `python verify_finite.py` for the primes from 5 through 251. Computation of
an integer witness uses approximate arithmetic. All acceptance tests—including
logarithm enclosures via the rational atanh series—use exact integer and
Fraction arithmetic (zero Decimal.ln or float reliance in any acceptance test).
"""

from fractions import Fraction as F
from functools import lru_cache
from math import exp, isqrt, log


def root_bracket(p, bits=75):
    """Sign-test the tilted mean polynomial by integer Horner evaluation."""
    n = p - 1
    den = 1 << bits
    low, high = 0, den
    while high - low > 1:
        m = (low + high) // 2
        val = 3 * n - n
        den_power = 1
        for j in range(n - 1, -1, -1):
            den_power *= den
            val = m * val + (3 * j - n) * den_power
        if val == 0:
            return F(m, den), F(m, den)
        if val < 0:
            low = m
        else:
            high = m
    return F(low, den), F(high, den)


def witness(p, theta):
    """Symmetric iterative scaling, followed by integer quantization."""
    n = p - 1
    target = [theta**j for j in range(p)]
    normalizer = sum(target)
    target = [x / normalizer for x in target]
    phi = [1.0] * p
    for _ in range(10000):
        mass = [phi[a] * sum(phi[b] * phi[n - a - b] for b in range(p - a))
                for a in range(p)]
        total = sum(mass)
        errors = [log(v * total / m) for v, m in zip(target, mass)]
        if max(abs(error) for error in errors) < 2e-13:
            break
        phi = [v * exp(error / 3) for v, error in zip(phi, errors)]
    scale = max(phi)
    return [max(1, round((2**48) * x / scale)) for x in phi]


def ln_one_to_two_bounds(y):
    """Pure-rational atanh series enclosure of ln(y) for 1 <= y <= 2."""
    assert 1 <= y <= 2
    if y == 1:
        return F(0), F(0)
    u = (y - 1) / (y + 1)  # 0 < u <= 1/3
    v = u * u               # 0 < v <= 1/9
    lo = 2 * sum(u * (v**k) / (2 * k + 1) for k in range(9))
    hi = lo + 2 * u * (v**9) / (19 * (1 - v))
    return lo, hi


LN2_LO, LN2_HI = ln_one_to_two_bounds(F(2))


@lru_cache(maxsize=None)
def ln_integer_bounds(x):
    """Pure-rational outward bounds on ln(x) for positive integer x."""
    assert x >= 1
    if x == 1:
        return F(0), F(0)
    k = x.bit_length() - 1
    lo, hi = ln_one_to_two_bounds(F(x, 1 << k))
    return lo + k * LN2_LO, hi + k * LN2_HI


def ln_bounds(x):
    x = F(x)
    if x == 1:
        return F(0), F(0)
    a, b = ln_integer_bounds(x.numerator)
    c, d = ln_integer_bounds(x.denominator)
    return a - d, b - c


def check_orbit_repair(marginal, low, high, smallest_atom, epsilon):
    """Verify a nonnegative exact correction with the target algebraic marginal.

    Write delta_i=v_i-m_i and c_i=sum_{j>=i}delta_j. The equal first
    moments give sum_{i=1}^n c_i=0. For 2<=i<=n subtract the uniform
    permutation orbit of (1,n-i,i-1) from the orbit of (0,n-i,i); call
    the signed measure B_i. Its marginal, times 3, is E_i-E_1, where
    E_i=e_i-e_{i-1}. Thus C=sum_{i=2}^n 3*c_i*B_i has marginal delta.
    Each signed orbit difference has absolute mass <=1 at every point.
    The verified bound 3*sum|c_i| < epsilon * min_atom proves the exact
    residual epsilon*Q+C is positive. Its total mass is epsilon.
    """
    scale = 10**23
    lo_num = (low.numerator * scale) // low.denominator
    hi_num = -((-high.numerator * scale) // high.denominator)
    powers_lo, powers_hi = [scale], [scale]
    for _ in range(1, len(marginal)):
        powers_lo.append(powers_lo[-1] * lo_num // scale)
        powers_hi.append(-((-powers_hi[-1] * hi_num) // scale))
    z_lo, z_hi = sum(powers_lo), sum(powers_hi)
    c_lo = c_hi = 0
    total_bound = 0
    for j in range(len(marginal) - 1, 1, -1):
        q = marginal[j]
        v_lo = powers_lo[j] * scale // z_hi
        v_hi = -((-powers_hi[j] * scale) // z_lo)
        m_lo = q.numerator * scale // q.denominator
        m_hi = -((-q.numerator * scale) // q.denominator)
        c_lo += v_lo - m_hi
        c_hi += v_hi - m_lo
        total_bound += max(abs(c_lo), abs(c_hi))
    assert F(3 * total_bound, scale) < epsilon * smallest_atom


def certify(p):
    """Return a rigorous rational lower bound, in bits, on H_2(eta*) - H_2(v)."""
    n = p - 1
    k = (p + 1) // 2
    counts = [0] * p
    for a in range(p):
        for c in range(p - a):
            counts[(3 * c - a) % p] += 1
    assert counts == [k] * p

    low, high = root_bracket(p)
    w = witness(p, float((low + high) / 2))
    masses = [w[a] * sum(w[b] * w[n - a - b] for b in range(p - a))
              for a in range(p)]
    total = sum(masses)
    marginal = [F(mass, total) for mass in masses]
    assert sum(marginal) == 1
    assert sum(j * v for j, v in enumerate(marginal)) == F(n, 3)
    epsilon = F(1, 10**4)
    retained = 1 - epsilon
    smallest = min(w[a] * w[b] * w[n - a - b] for a in range(p) for b in range(p - a))
    check_orbit_repair(marginal, low, high, F(smallest, total), epsilon)
    z_upper = (1 - high**p) / (1 - high)

    h_q_lower = ln_bounds(total)[0] - 3 * sum(
        m * ln_bounds(x)[1] for m, x in zip(marginal, w))
    h_v_upper = ln_bounds(z_upper)[1] - F(n, 3) * ln_bounds(high)[0]
    slack_nats = retained * h_q_lower - h_v_upper - ln_bounds(k)[1]
    assert slack_nats > 0, (p, float(slack_nats))
    return slack_nats / ln_bounds(2)[1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    primes = [p for p in range(5, 252) if all(p % d for d in range(2, isqrt(p) + 1))]
    for p in primes:
        lower = certify(p)
        whole, digits = divmod(lower * 10**8 // 1, 10**8)
        print(f"{p:3}  {whole}.{digits:08d} bits", flush=True)
