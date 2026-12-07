"""Check a uniform tail bound for four pairwise independent linear forms.

The proof in the accompanying tail lemma supplies the algebraic inequalities.
All comparisons here use exact fractions. No loop runs up to the cutoff.
"""
from fractions import Fraction as F


CUTOFF = 5_000_000
GAP_LENGTH = 224
SERIES_TERMS = 16
HALF_INTERVALS = 512


def continuum_bounds():
    """Enclose F(1), F'(1), g, and the grid average of g squared."""
    coefficients = [F(1)]
    for j in range(SERIES_TERMS):
        numerator = 2*j*(2*j - 1) + 6
        denominator = 3*(2*j + 1)*(2*j + 2)
        coefficients.append(coefficients[-1] * F(numerator, denominator))

    value_lower = sum(coefficients)
    derivative_lower = sum(2*j*c for j, c in enumerate(coefficients))
    last = coefficients[-1]
    # Relative to the last retained term, the subsequent ratios are at most 1/3.
    value_tail = last / 2
    derivative_tail = last * (SERIES_TERMS + F(3, 2))
    derivative_upper = derivative_lower + derivative_tail
    d_lower = value_lower + derivative_lower
    d_upper = d_lower + value_tail + derivative_tail
    minimum_lower = F(4, 3) / d_upper
    maximum_upper = 2 * (value_lower + value_tail) / d_lower
    collision_upper = F(8, 3) * derivative_upper / (value_lower + derivative_upper)

    integral_upper = F(0)
    for j in range(1, HALF_INTERVALS + 1):
        # Use the increasing right endpoint on [0,1/2]. Here t=2u.
        t = F(j, HALF_INTERVALS)
        value = sum(c*t**(2*k) for k, c in enumerate(coefficients))
        g_upper = (value + value_tail) / ((F(3, 4) - t*t/4) * d_lower)
        integral_upper += g_upper**2 / HALF_INTERVALS

    assert minimum_lower > F("0.2405")
    assert maximum_upper < F("0.823")
    assert collision_upper < F("1.5700")
    return minimum_lower, maximum_upper, collision_upper, integral_upper


def check():
    p = CUTOFF
    g_min, g_max, continuum_collision, integral_square = continuum_bounds()
    # For every larger p, p times the grid-transport average distance
    # is at most this value. It is a coupling bound; optimality is unnecessary.
    transport = F(2*p - 1, 6*(p - 1))
    assert 16*transport < 6
    assert 2*g_max + 3*(4 + g_max)*transport < 7
    assert 6 + 28*g_max < 30
    grid_square = integral_square + 8*g_max*transport/p
    assert grid_square < F("0.18")

    b = GAP_LENGTH
    epsilon = F(1, p) + F(3, 4*b) + F((b - 1)*(b - 2), 6*p)
    spectral_gap = F(1, 2) - 4*epsilon
    residual = F(7, p) + 4*g_max*epsilon
    assert spectral_gap > F("0.48")
    cross_norm = F("1.324")
    assert 3*(F(7, 12) + F(5, 12*p*p)) < cross_norm**2
    correction = (1 + 2*cross_norm/spectral_gap) * residual / (F(1, 2) - epsilon)
    assert correction < F("0.217") < g_min

    collision = (continuum_collision + F(30, p)
                 + 16*grid_square*epsilon + 4*residual**2/spectral_gap)
    rank_one_long = collision * (1 + F(1, p))**2 / 4
    rank_one_swap = collision**3 * (1 + F(1, p*p))**2 / 4
    # The explicitly rounded bounds used in the lemma also pass.
    assert collision < F("1.586659")
    assert rank_one_long < F("0.397")
    assert rank_one_swap < F("0.9986")
    print(f"All primes p >= {p:,}: all four marginal equations admit positive weights.")
    print("Exact upper bounds: correction < 0.217, p^3 c < 1.586659,")
    print("p L^2 c < 0.397 and p R_0^2 c^3 < 0.9986.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
