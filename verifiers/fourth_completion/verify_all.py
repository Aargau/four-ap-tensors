"""Run all component checks for the fourth-completion entropy proof (C03 / WS-2).

Use Python 3.9+ with the standard library and assertions enabled (no -O).
Floating point proposes finite witnesses and root brackets only; every
acceptance comparison uses exact integer/Fraction arithmetic or outward-rounded
Decimal intervals (with the [0, 1] boundary clamp in continuum_entropy.py).
Also certifies Gamma_{p,3} > sqrt(p * Gamma_{p,4}) for every prime p >= 5.
"""
from decimal import Decimal
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from continuum_coefficients import verify as verify_coefficients
from continuum_entropy import verify as verify_entropy
from continuum_parameters import L_AT_ZERO, verify as verify_parameters
from verify_finite import certify, root_bracket


def exp_bounds(x, terms=18):
    """Exact rational lower/upper Taylor bounds for exp(x) on 0 <= x <= 4."""
    assert 0 <= x <= 4 and terms >= 12
    lo = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        lo += term
        term *= x / (k + 1)
    # Remaining geometric ratio <= x / (terms + 1) < 1
    rem_ratio = x / (terms + 1)
    assert rem_ratio < 1
    hi = lo + term / (1 - rem_ratio)
    return lo, hi


def verify_norm_comparison():
    """Certify Gamma_{p,3}^2 > p * Gamma_{p,4} for every prime p >= 5.

    1) Convex dominance Unif{0, 1/(p-1), ..., 1} >=_cx Unif[0, 1] implies
       Gamma_{p,3} / p >= c_3 := min_{L > 0} ((1 - e^{-L}) / L) e^{L / 3} for every p >= 2.
       Using the certified root bracket L_AT_ZERO of c_3 gives c_3 > 0.841434.
    2) For p >= 47, evaluating Gamma_{p,4} / p at t_4 = exp(-L / p) with L = 18/5 and
       applying midpoint convexity of exp(-L x) on [j/p, (j+1)/p] gives
         Gamma_{p,4} / p <= exp(L/4 + L/(4p)) * (1 - exp(-L)) / L
       (monotone decreasing in p >= 47), certifying sqrt(Gamma_{p,4} / p) < 0.823045 < c_3
       using the upper Taylor bracket on exp(L) so 1 - 1/e_L_hi upper-bounds 1 - exp(-L).
    3) For all 12 primes 5 <= p <= 43, exact rational brackets on theta_{p,3} and rational test
       points t_4 in (0, 1) certify Gamma_{p,3}^2 > p * Gamma_{p,4} directly.
    """
    l_lo, l_hi = L_AT_ZERO
    e_minus_l_hi = Fraction(1) / exp_bounds(l_lo)[0]
    e_l3_lo = exp_bounds(l_lo / 3)[0]
    c3_lower = ((1 - e_minus_l_hi) / l_hi) * e_l3_lo
    assert c3_lower > Fraction("0.841434")

    # Analytic tail p >= 47 at L = 18/5 via midpoint convexity of exp(-L x)
    L4 = Fraction(18, 5)
    _, e_L4_hi = exp_bounds(L4)
    one_minus_exp_hi = 1 - Fraction(1) / e_L4_hi
    p_tail = 47
    _, e_shift_hi = exp_bounds(L4 / 4 + L4 / (4 * p_tail))
    midpoint_ub_tail = e_shift_hi * (one_minus_exp_hi / L4)
    assert midpoint_ub_tail < Fraction("0.823045")**2
    assert midpoint_ub_tail < c3_lower**2

    # Also verify the corrected Euler-Maclaurin bound (< 0.831390^2 < c_3^2)
    _, e_quarter_hi = exp_bounds(L4 / 4)
    em_ub_tail = (one_minus_exp_hi / L4
                  + one_minus_exp_hi / (2 * p_tail)
                  + L4**2 / (12 * p_tail**2)) * e_quarter_hi
    assert em_ub_tail < Fraction("0.831390")**2
    assert em_ub_tail < c3_lower**2

    # Finite primes 5 <= p <= 43 by pure Fraction evaluation at rational t_4 = 1 - 16/(5p)
    finite_primes = [p for p in range(5, p_tail)
                     if all(p % d for d in range(2, isqrt(p) + 1))]
    for p in finite_primes:
        t4 = Fraction(3, 5) if p in (5, 7) else 1 - Fraction(16, 5 * p)
        assert 0 < t4 < 1
        th_lo, th_hi = root_bracket(p, bits=40)
        z3_lo = sum(th_lo**j for j in range(p))
        z4_at_t4 = sum(t4**j for j in range(p))
        exp_t4 = (3 * (p - 1)) // 2
        assert 2 * exp_t4 == 3 * (p - 1)
        assert (z3_lo**12) * (t4**exp_t4) > (p**6) * (z4_at_t4**6) * (th_hi**(4 * (p - 1)))


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    primes = [p for p in range(5, 252)
              if all(p % i for i in range(2, isqrt(p) + 1))]
    lower, worst = min((certify(p), p) for p in primes)
    assert lower > Fraction(1, 10)
    whole, digits = divmod(lower * 10**8 // 1, 10**8)
    print(f"Finite range: {len(primes)} primes through 251 (pure Fraction), "
          f"min certified bound >= {whole}.{digits:08d} bits (at p={worst}).",
          flush=True)

    verify_parameters()
    verify_coefficients()
    positive, joint_kl = verify_entropy(96)
    assert positive > Decimal(".09812")
    assert joint_kl < Decimal(".149724")
    # The parameter check proves ln(p/Gamma_{p,3}) > .166 nats; ln(2) < .7.
    assert Fraction(".166") - Fraction(".149724") > Fraction(".023") * Fraction(".7")
    verify_norm_comparison()
    print(f"Infinite range: G >= {positive}, joint KL <= {joint_kl} nats.")
    print("Verified Gamma_{p,3} > sqrt(p * Gamma_{p,4}) for every prime p >= 5.")
    print("C03 PASS: Delta_p > 0.023 bits for every prime p >= 5.")


if __name__ == "__main__":
    main()
