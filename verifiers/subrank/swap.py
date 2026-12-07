"""Exact uniform Gibbs bound for swap collisions on the four-digit central slice."""

from fractions import Fraction as F
from math import factorial


# Coefficients in ascending powers of x = p**(-2). Z is divided by p**4.
PARTITION = (
    F(32863813, 28828800), F(89175701, 86486400), -F(50478907, 19958400),
    F(478691, 259200), -F(178781, 604800), -F(7344047, 19958400),
    F(54033323, 259459200), -F(961087, 28828800),
)
LOG_LOWER = (
    F(2941, 20160), -F(5, 48), -F(91, 1440), F(155, 1008), -F(127, 960),
)


def polynomial(coefficients, x):
    return sum(c * x**j for j, c in enumerate(coefficients))


def check_interpolation():
    for p in range(1, 18):
        x = F(1, p*p)
        tilt = [F((2*i-p+1)**2, 2*p*p) for i in range(p)]
        convolution = [F(0)] * (2*p-1)
        for i, y in enumerate(tilt):
            for j, z in enumerate(tilt):
                convolution[i+j] += (1+y)*(1+z)
        partition = sum(v**3 for v in convolution) / p**4
        assert partition == polynomial(PARTITION, x)
        lower = sum(sum((-1)**(k-1)*y**k/k for k in range(1, 5))
                    for y in tilt) / p
        assert lower == polynomial(LOG_LOWER, x)
    # For s < p, 4*p**4 times the convolution entry is the sum from
    # i=0 to s of a polynomial of total degree four in p,s,i.
    # Faulhaber therefore makes this entry's numerator a polynomial of
    # total degree <=5 in p,s. Reversal gives the remaining entries.
    # Cubing and summing shows that 64*p**16 * (Z/p**4) has degree <=16
    # in p. Also p**9 times the fourth-order logarithm bound has degree
    # <=9. The exact evaluations above prove both identities for all p.


def verify():
    check_interpolation()
    x = F(1, 103**2)
    z = PARTITION[0] + sum(max(F(0), c)*x**j
                           for j, c in enumerate(PARTITION) if j)
    lower = LOG_LOWER[0] + sum(min(F(0), c)*x**j
                              for j, c in enumerate(LOG_LOWER) if j)
    deficit = F(74415, 100000)
    target = 6*lower-deficit
    assert target > 0
    assert z < sum(target**j / factorial(j) for j in range(8))
    # Hence log(Z/p**4) - 6 * mean(log f_i) < -deficit in natural units.
    return deficit


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Verified uniform swap-entropy deficit in nats for p >= 103:", verify())
