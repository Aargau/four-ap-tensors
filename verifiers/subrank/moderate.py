"""Exact constants for the common-even, finite-prime subrank tail."""

from fractions import Fraction as F
from math import factorial

from swap import verify as swap_deficit
from tail import HALF_INTERVALS, SERIES_TERMS, continuum_bounds


CUTOFF = 42_500
GAP_LENGTH = 43


def weighted_square_integral():
    """Bound the integral of D*g^2 by an increasing right Riemann sum."""
    cs = [F(1)]
    for j in range(SERIES_TERMS):
        cs.append(cs[-1] * F(2*j*(2*j-1)+6, 3*(2*j+1)*(2*j+2)))
    d_lo = sum((2*j+1)*c for j, c in enumerate(cs))
    tail = cs[-1]/2
    total = F(0)
    for j in range(1, HALF_INTERVALS+1):
        t = F(j, HALF_INTERVALS)
        f_hi = tail + sum(c*t**(2*k) for k, c in enumerate(cs))
        total += f_hi**2 / (d_lo**2 * (3-t**2)/4)
    return total / HALF_INTERVALS


def verify(p=CUTOFF, gap=GAP_LENGTH):
    """A check at p proves the bounds for every larger prime with fixed gap."""
    assert p >= 103
    g_lo, g_hi, continuum_collision, integral_square = continuum_bounds()
    transport = F(2*p-1, 6*p*(p-1))
    assert 2*g_hi/p + 3*(4+g_hi)*transport < F(7,p)
    assert 16*transport < F(6,p)
    assert 6+28*g_hi < 30
    sample_error = F(28,p)
    grid_square = integral_square + 8*g_hi*transport
    square_increment = 2*g_hi*sample_error + sample_error**2
    square = grid_square + square_increment
    assert square < F(".181")
    # |(D*g^2)'| <= g_hi^2 + 6*g_hi, and 0 <= D_p-D <= 1/(2p).
    d_max = F(3,4) + F(1,4*p*p)
    weighted_square = (weighted_square_integral() + (g_hi**2+6*g_hi)*transport
                       + g_hi**2/(2*p) + d_max*square_increment)
    assert weighted_square < F(".110")

    offset = F(1,p) + F((gap-1)*(gap-2),6*p)
    eps = F(3,4*gap) + offset
    rho = F(4,gap) + 8*offset
    assert rho < F(".15") and 8*eps < 1
    displacement = 8*eps*(g_hi+sample_error)/(1-8*eps)
    assert g_lo-sample_error-displacement > F(".03")

    full_collision = continuum_collision + F(30,p) + F(392,p*p)
    deleted_energy = 16*(weighted_square/gap + offset*square)
    collision = full_collision + deleted_energy/(1-rho)
    deficit = swap_deficit()
    assert collision < sum((F(2,3)*deficit)**j / factorial(j) for j in range(9))
    assert collision*(1+F(1,p))**2 < 4
    return eps, rho, displacement, collision


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    eps, rho, displacement, collision = verify()
    print(f"Verified for all primes p >= {CUTOFF}.")
    for label, value in (("row deletion", eps), ("relative norm", rho),
                         ("pointwise displacement", displacement), ("p^3 collision", collision)):
        ceiling = -((-value.numerator * 10**8) // value.denominator)
        whole, digits = divmod(ceiling, 10**8)
        print(f"{label} <= {whole}.{digits:08d}")
