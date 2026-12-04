"""Exact certificates for Mythos's four rational fourth-coordinate checkpoints.

Run with Python 3 from the repository root. Only the displayed lower endpoints
and the integer potentials are inputs. The upper endpoints are one unit higher
in the ninth decimal place. The search that found the potentials is unnecessary.
"""

from fractions import Fraction as F
from itertools import accumulate


# Integer potential (its scale cancels), lower base, lower entropy margin in bits.
ROWS = (
    ((10, 10, 8, 7, 6, 7, 10), "6.149096432", "0.179140321"),
    ((100, 99, 85, 71, 63, 66, 100), "6.156189823", "0.178481688"),
    ((100, 106, 96, 82, 69, 58, 50, 46, 47, 56, 100),
     "9.533596877", "0.199906533"),
    ((100, 109, 101, 87, 74, 62, 53, 46, 42, 40, 42, 53, 100),
     "11.219814720", "0.205804468"),
)

# Trial t for Gamma_{p,4} and a convenient rigorous upper bound on the norm base.
NORM_TRIALS = {7: ("0.65", "6.025"), 11: ("0.75", "9.301"), 13: ("0.78", "10.936")}
UNIT = F(1, 10**9)


def reduced_log(x):
    """Enclose ln(x) for 1 <= x <= 2 by summing the atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    power = z
    low = F(0)
    for odd in range(1, 40, 2):
        low += 2 * power / odd
        power *= z**2
    high = low + 2 * power / (41 * (1 - z**2))
    # Keep intermediate denominators small, rounding outwards exactly.
    scale = 10**18
    return F(low * scale // 1, scale), F(-(-high * scale // 1), scale)


LN2_LOW, LN2_HIGH = reduced_log(F(2))


def log_bounds(x):
    """Enclose ln(x) for a positive rational x >= 1."""
    assert x >= 1
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**exponent:
        exponent -= 1
    low, high = reduced_log(x / 2**exponent)
    return low + exponent * LN2_LOW, high + exponent * LN2_HIGH


def entropy_bounds(masses):
    """Natural-log entropy of an integer histogram."""
    total = sum(masses)
    low = high = F(0)
    for mass in masses:
        if mass:
            probability = F(mass, total)
            left, right = log_bounds(1 / probability)
            low += probability * left
            high += probability * right
    return low, high


def digit_masses(phi):
    p = len(phi)
    nu = [0] * p
    eta = [0] * p
    inv_two = pow(2, -1, p)
    for a in range(p):
        for c in range(p - a):
            b = p - 1 - a - c
            weight = phi[a] * phi[b] * phi[c]
            nu[a] += weight
            eta[((3 * (c + 1) - a) * inv_two) % p] += weight
    assert sum(nu) == sum(eta)
    assert 3 * sum(i * w for i, w in enumerate(nu)) == (p - 1) * sum(nu)
    return nu, eta


def nine_places(value):
    scaled = value / UNIT
    assert scaled.denominator == 1
    whole, fraction = divmod(int(scaled), 10**9)
    return f"{whole}.{fraction:09d}"


def check(phi, base_text, margin_text):
    p = len(phi)
    nu, eta = digit_masses(phi)
    # Strict majorization by nu is a separate, integer-only entropy-order proof.
    nu_sums = list(accumulate(sorted(nu, reverse=True)))
    eta_sums = list(accumulate(sorted(eta, reverse=True)))
    assert all(n > e for n, e in zip(nu_sums[:-1], eta_sums[:-1]))

    nu_low, nu_high = entropy_bounds(nu)
    eta_low, eta_high = entropy_bounds(eta)
    base, margin = F(base_text), F(margin_text)
    assert log_bounds(base)[1] < nu_low <= nu_high < log_bounds(base + UNIT)[0]
    assert margin * LN2_HIGH < eta_low - nu_high
    assert eta_high - nu_low < (margin + UNIT) * LN2_LOW

    t, norm_upper = map(F, NORM_TRIALS[p])
    z = sum(t**i for i in range(p))
    # Raising sqrt(p * Z(t) * t^(-(p-1)/4)) to the eighth clears the root.
    assert (p * z)**4 < norm_upper**8 * t**(p - 1)
    assert norm_upper < base
    print(f"p={p}: base in ({base_text}, {nine_places(base + UNIT)}), "
          f"margin in ({margin_text}, {nine_places(margin + UNIT)}) bits, "
          f"norm base < {NORM_TRIALS[p][1]}; strict majorization passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This certificate uses assertions. Run Python without -O.")
    for row in ROWS:
        check(*row)
