"""Uniform AP swap-relation bound at every prime p >= 2,000.

Uses the AP row-gap lemma in progression-swap-entropy.md and the companion
mixture.py bound W < 1.00313 and surplus > 0.05257270 for p >= 2,000.
The sums below bound the hole-dependent part. All
arithmetic is exact. The integration variables in the certificate are dummy
parameters bounding counts of discrete planes for every p simultaneously.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor


P = 2000
RADIAL_BINS = 200
ANGULAR_BINS = 100
SCALE = 10**9
BETA = F(3, 2)
W_UPPER = F("1.004")
LOCAL_COST = F("2.773")
SPLIT = F(1, 20)


def exp_series(x, degree=16):
    """Positive Taylor partial sum, therefore a lower bound for exp(x)."""
    assert x >= 0
    term = total = F(1)
    for j in range(1, degree + 1):
        term *= x/j
        total += term
    return total, term


@lru_cache(None)
def density_cap(m):
    """Upper bound on holes per row or column divided by its length >= m."""
    return min(F(1, 2), *(F(1, b+1) + (1 + F(b*(b-1), 6))/m
                          for b in range(1, 65)))


def cost(tau):
    if tau < F(1, 5):
        return 1 / (1 - 2*tau)
    return LOCAL_COST


def corner():
    """All three choices of shortest plane with its normalized length <= 1/20."""
    assert (P*SPLIT).denominator == 1
    other_cost = cost(density_cap(P*(1-SPLIT)))
    total = F(0)
    for j in range(1, int(P*SPLIT) + 1):
        upper_radius = F(j+1, P)
        tau = density_cap(F(j))
        total += F(2, P)*upper_radius*tau*(
            cost(tau) + 2*other_cost*upper_radius/(1-SPLIT))
    return total


@lru_cache(None)
def axis_bounds(radius_low, deviation_low):
    """Scaled integer enclosures in one direction; deviation is 1-radius."""
    tau = density_cap(P*radius_low)
    penalty = ceil(SCALE*cost(tau)/(3*radius_low))
    shape = floor(SCALE*exp_series(BETA*deviation_low**2)[0])
    exponent = BETA*(deviation_low**2/2 + (radius_low**2 - F(1, P*P))/6)
    fiber = exp_series(exponent)[0]
    gain = F(2, 3)*radius_low*(2*fiber - F("2.118")*tau)/W_UPPER
    assert gain > 0
    return penalty, shape, floor(SCALE*gain)


def interior():
    """Bound both orientations of the swap relative to the shortest plane."""
    angular = [axis_bounds(1-F(j+1, ANGULAR_BINS), F(j, ANGULAR_BINS))
               for j in range(ANGULAR_BINS//2 + 1)]
    total = [F(0), F(0)]
    first = floor((SPLIT - F(1, P))*RADIAL_BINS)
    for i in range(first, RADIAL_BINS):
        low = max(SPLIT, F(i, RADIAL_BINS))
        high = min(F(1), F(i+1, RADIAL_BINS) + F(1, P))
        axis = axis_bounds(low, 1-high)
        # The two other absolute deviations are <= 1-low and sum to <= high.
        last = min(floor((1-low)*ANGULAR_BINS), floor(high*ANGULAR_BINS))
        assert last < len(angular)
        largest = [0, 0]
        for j in range(last + 1):
            v = angular[j]
            for k in range(min(last, floor(high*ANGULAR_BINS) - j) + 1):
                w = angular[k]
                penalty = axis[0] + v[0] + w[0]
                shape = axis[1]*v[1]*w[1]
                # Store upper bounds in units of 1/SCALE.
                for orientation, gain in ((0, axis[2]), (1, v[2])):
                    signed = penalty - (shape*gain // SCALE**3)
                    largest[orientation] = max(largest[orientation], signed)
        weight = F(2, RADIAL_BINS)*high**2*density_cap(P*low)
        total[0] += weight*largest[0]/SCALE
        total[1] += 2*weight*largest[1]/SCALE
    return total


def check():
    upper, term = exp_series(F(3, 4))
    assert upper + term*F(3, 4)/(17-F(3, 4)) < F("2.118")
    assert exp_series(LOCAL_COST/4)[0] > 2
    singular = corner()
    fixed_shortest, other_shortest = interior()
    total = singular + fixed_shortest + other_shortest
    assert total < F("0.040472") < F("0.05257270")
    for label, upper_bound in (("corner", singular),
                               ("fixed pair in shortest partition", fixed_shortest),
                               ("two other shortest partitions", other_shortest),
                               ("total excess penalty", total)):
        print(f"{label}: <= {ceil(10**6*upper_bound)}/1000000 nats")
    print(f"Uniform swap bound passes at every AP prime p >= {P}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
