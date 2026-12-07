"""Exact bounds for the geometric parameter used in the continuum witness.

Write N=p-1, h=1/(N+2), d=1-theta and L=d/h. The density of the mixing
coordinate is f(x)=f(1)*(1-h*L*(1-x))^(-1/h) for 0<=x<=1. The same
formulas extend continuously to h=0. This module proves, for 0<=h<=1/252,

    2.13868032 < L < 2.14912581
     .28362473 < f(1) < .28427762.

Run with Python 3.9+; no external dependencies. All comparisons are rational.
"""

from fractions import Fraction as F
from math import factorial


H_MAX = F(1, 252)
L_AT_ZERO = F("2.14912579990"), F("2.14912579992")
L_AT_MAX = F("2.13868032764"), F("2.13868032767")
L_LOWER, L_UPPER = F("2.13868032"), F("2.14912581")
F1_LOWER, F1_UPPER = F(".28362473"), F(".28427762")


def weight(k):
    return F(k - 1, 3 * (k + 1) * (k + 2))


def moment_bounds(h, L, terms=30):
    """Bound sum of weight(k)*e[k], k>=2, where e is the shape's series."""
    assert 0 <= h <= H_MAX and 0 < L <= F("2.15") and terms >= 8
    total, e = 0, F(1)
    for k in range(1, terms + 1):
        e *= L * (1 + (k - 1) * h) / k
        if k >= 2:
            total += weight(k) * e
    # e[k+1]/e[k] <= L*(1/(k+1)+h). The moment weight is decreasing for k>=4.
    ratio = L * (F(1, terms + 1) + h)
    assert ratio < 1
    return total, total + weight(terms) * e * ratio / (1 - ratio)


def verify():
    # f has mean 1/3 exactly when the integral of (2/3-u)*m(u) is
    # zero for m(u)=(1-h*L*u)^(-1/h). Termwise integration gives
    # sum_{k>=2} weight(k)*e[k]=1/6. The left-hand side is strictly
    # increasing in L, nondecreasing in h. Its positive root L(h)
    # therefore lies between its endpoint roots.
    for h, brackets in ((F(0), L_AT_ZERO), (H_MAX, L_AT_MAX)):
        assert moment_bounds(h, brackets[0])[1] < F(1, 6)
        assert moment_bounds(h, brackets[1])[0] > F(1, 6)
    assert L_LOWER < L_AT_MAX[0] and L_AT_ZERO[1] < L_UPPER

    # The normalization follows from the truncated-geometric mean formula:
    # f(1)=(N+1)d*theta^(N+1)/(1-theta^(N+1))=1-(N+3)d/3.
    # Set D=(1+h)L. At fixed D, (1+h)*d/dh log(e[k]) equals
    # sum_{j=0}^{k-1}(j-1)/(1+jh). For k>=4 this quantity is positive
    # and increases with k. The k=4,5 derivatives more than pay for the
    # two negative k=2,3 derivatives throughout the root interval.
    q4 = (-1 + 1 / (1 + 2 * H_MAX) + 2 / (1 + 3 * H_MAX)) / (1 + H_MAX)
    q5 = q4 + 3 / ((1 + 4 * H_MAX) * (1 + H_MAX))
    assert q4 >= F("1.9") and q5 >= F("4.8")
    assert 2 * H_MAX < F(".008")
    lo, hi = F("2.13"), F("2.15")
    assert lo < L_LOWER < L_UPPER < hi
    gain = (F("1.9") * weight(4) * lo**4 / factorial(4)
            + F("4.8") * weight(5) * lo**5 / factorial(5))
    cost = (weight(2) * hi**2 * (1 + H_MAX) / 2
            + F(".008") * weight(3) * hi**3 * (1 + H_MAX) * (1 + 2 * H_MAX) / 6)
    assert gain > cost
    # Thus M_h at fixed D is positive, while M_D is also positive:
    # D(h) decreases and f(1)=1-D(h)/3 increases. The shape series and
    # its derivatives converge uniformly near this compact parameter box.
    assert F1_LOWER < 1 - L_AT_ZERO[1] / 3
    assert 1 - (1 + H_MAX) * L_AT_MAX[0] / 3 < F1_UPPER

    # Bound the finite-p entropy ceiling below by .166 nats. Evaluate the
    # variational expression for Gamma at exp(-2/N). A left integral bound
    # for decreasing exp(-2x) gives Gamma/p <= exp(2/3)*(J+(1-J)/251),
    # J=(1-exp(-2))/2. Enclose the two needed exponentials by Taylor sums.
    def exp_upper(x):
        term, series = F(1), F(1)
        for k in range(1, 15):
            term *= x / k
            series += term
        return series + term * x / 15 / (1 - x / 16)

    assert exp_upper(F(2)) < F(739, 100)
    assert exp_upper(F(2, 3) + F(".166")) < F(23, 10)
    j_upper = (1 - F(100, 739)) / 2
    assert F(23, 10) * (j_upper + (1 - j_upper) / 251) < 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    verify()
    print("Verified rational parameter bounds for 0 <= h <= 1/252.")
