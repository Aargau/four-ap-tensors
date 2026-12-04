"""Check the base-five endpoint distinctions and optimizer with exact fractions."""

from fractions import Fraction as F
from itertools import permutations, combinations

def z(t):
    return sum(t**i for i in range(5))

def critical(t):
    return 8*t**4 + 5*t**3 + 2*t**2 - t - 4

def fourth(row):
    a, b, c = row
    return (3*a + b) % 5

orbits = [(4,0,0), (3,1,0), (2,2,0), (2,1,1)]
groups = [set(permutations(o)) for o in orbits]
counts = [[sum(fourth(r) == j for r in group) for j in range(5)]
          for group in groups]
assert counts == [[1,0,1,0,1], [1,2,0,2,1], [0,1,1,1,0], [1,0,1,0,1]]
rows = set.union(*groups)
for a, b, c in rows:
    x = [a, (-3*b) % 5, (c+1) % 5, fourth((a,b,c))]
    assert len({(y-x0) % 5 for x0, y in zip(x, x[1:])}) == 1
for r, t in combinations(rows, 2):
    if any(x == y for x, y in zip(r,t)) or fourth(r) == fourth(t):
        assert r[0]-r[2] != t[0]-t[2]
lo, hi = F(704,1000), F(705,1000)
assert critical(lo) < 0 < critical(hi)
# Rational upper and lower bounds on the masses needed to control max(eta).
vmin = [lo**i/z(hi) for i in range(5)]
vmax = [hi**i/z(lo) for i in range(5)]
amin, amax = 3*vmin[4], 3*vmax[4]
bmin, bmax = 3*vmin[3], 3*vmax[3]
cmin, cmax = 3*vmin[0]-2*amax-bmax, 3*vmax[0]-2*amin-bmin
assert min(amin, bmin, cmin, 1-amax-bmax-cmax) > 0
assert max((1-cmin)/3-bmin/6, (bmax+cmax)/3, (1-bmin)/3) < F(".22")
assert z(F(".7"))**3 / F(".7")**4 < F(9,2)**3
for _ in range(80):
    mid = (lo+hi)/2
    if critical(mid) > 0:
        hi = mid
    else:
        lo = mid
assert F("4.461577765702")**3 < z(lo)**3/hi**4
assert z(hi)**3/lo**4 < F("4.461577765703")**3
print("Digit identities, orbit counts, entropy margin and rate enclosure passed.")
