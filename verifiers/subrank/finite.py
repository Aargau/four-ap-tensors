"""Exact finite certificates for the four-progression uniform-marginal repair.

Run python finite.py 5 2003 --jobs 4 to check the complete finite range. Each printed PASS is
certified using integers and fractions. No third-party packages are needed.

With A the surviving slice incidence matrix, G'=AA^T/p^2. The full slice
has L² gap d0=(p+1)/(2p) on the orthogonal complement of its affine kernel.
If a leg-digit fibre is missing at most h entries, G' loses at most
4h/p² in operator norm. A positive solution y to G'y=1 gives the law
P=A^Ty/p³ and p³ sum(P²)=<y,1>. The residual bounds below enclose this
quantity and certify a positive solution. The rank-one collision criteria
tested at the end are the two short/long inequalities of the manuscript.
"""
import argparse
from array import array
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import isqrt


def primes(lo, hi):
    return [p for p in range(max(lo, 5), hi + 1)
            if all(p % j for j in range(2, isqrt(p) + 1))]


def holes(p):
    """Missing AP moments, encoded by c,e,k in base p.

    The four digits are (p-1-k, p-1-c-e+k, c, e). Rescaling z in the
    manuscript's binomial pair gives (1+3z/4)^c (1+z)^e. Each little-endian
    lane contains one coefficient modulo p. A Pascal update adds adjacent
    lanes, then conditionally subtracts p in each lane without carries.
    """
    n = p - 1
    width = ((2*p).bit_length() + 1 + 7) // 8
    bits = 8 * width
    guard = 1 << (bits-1)
    assert guard > 2*p
    mask = (1 << (p*bits)) - 1
    repeat = mask // ((1 << bits) - 1)
    guards = repeat * guard
    reduce_test = repeat * (guard - p)
    zero_test = repeat * (guard - 1)
    rho = 3 * pow(4, -1, p) % p
    ratios = [0] + [rho * pow(j, -1, p) % p for j in range(1, p)]
    result = array('I' if p**3 <= 2**32 else 'Q')
    through = [(1 << (bits*j)) - 1 for j in range(p+1)]
    for c in range(p):
        raw = bytearray((c+1)*width)
        value = 1
        for k in range(c+1):
            raw[k*width:(k+1)*width] = value.to_bytes(width, 'little')
            if k < c:
                value = value * (c-k) * ratios[k+1] % p
        row = int.from_bytes(raw, 'little')
        for e in range(p):
            s = c+e
            lo, hi = max(0, s-n), min(n, s)
            band = through[hi+1] ^ through[lo]
            missing = (guards ^ ((row + zero_test) & guards)) & band
            base = (c*p+e)*p
            while missing:
                flag = missing & -missing
                result.append(base + (flag.bit_length()-1)//bits)
                missing ^= flag
            row = (row + (row << bits)) & mask
            flags = ((row + reduce_test) & guards) >> (bits-1)
            row -= p*flags
    return result


def trial_weights(p, scale):
    # Rounding proposes integer coefficients. The residual and collision
    # checks below certify this particular trial using rational arithmetic.
    coef = [1.0]
    for j in range(15):
        coef.append(coef[-1]*((2*j)*(2*j-1)+6)/(3*(2*j+1)*(2*j+2)))
    normalization = sum((1+2*j)*a for j, a in enumerate(coef))
    row = []
    for t in range(p):
        x = (2*t/(p-1)-1)**2
        value = 4*sum(a*x**j for j,a in enumerate(coef)) / ((3-x)*normalization)
        row.append(round(scale*value))
    return [row[:] for _ in range(4)]


def cross(v):
    """Multiply by unnormalized cross block p-|t+z-(p-1)| in linear time."""
    p = len(v)
    tot = sum(v)
    h = sum((1+z)*a for z,a in enumerate(v))
    suffix = 0
    out = []
    for t in range(p):
        out.append(h)
        suffix += v[p-1-t]
        h += tot - 2*suffix
    return out


def residual(p, absent, weights, scale):
    n, p2 = p-1, p*p
    diag = cross([1]*p)
    transformed = [cross(v) for v in weights]
    total = list(map(sum, zip(*transformed)))
    r = [[p2*scale-diag[t]*v[t]-total[t]+transformed[i][t]
          for t in range(p)] for i,v in enumerate(weights)]
    counts = [[0]*p for _ in range(4)]
    a,b,c,d = weights
    ra,rb,rc,rd = r
    ha,hb,hc,hd = counts
    for code in absent:
        ce,k = divmod(code,p)
        i,j = divmod(ce,p)
        u,v = n-k,n-i-j+k
        w = a[u]+b[v]+c[i]+d[j]
        ra[u] += w
        rb[v] += w
        rc[i] += w
        rd[j] += w
        ha[u] += 1
        hb[v] += 1
        hc[i] += 1
        hd[j] += 1
    return r, max(map(max,counts))


def max_pair_energy(p, absent):
    """Compute the largest joint two-leg fibre square sum, across all 6 pairs."""
    n = p-1
    pairs = [(i,j) for i in range(4) for j in range(i+1,4)]
    E = [(p**4+p*p)//2]*6
    typ = 'H' if p < 65536 else 'I'
    loss = [array(typ,[0])*(p*p) for _ in pairs]
    for code in absent:
        ce,k = divmod(code,p)
        c,e = divmod(ce,p)
        t = n-k,n-c-e+k,c,e
        for h,(i,j) in enumerate(pairs):
            a,b = t[i],t[j]
            ix = a*p+b
            before = p-abs(a+b-n)-loss[h][ix]
            E[h] -= 2*before-1
            loss[h][ix] += 1
    return max(E)


def bound_text(x, places, upward):
    """Round this rational strictly outward, including exact grid points."""
    m = 10**places
    if upward:
        digits = x.numerator*m // x.denominator + 1
    else:
        digits = (x.numerator*m - 1) // x.denominator
    return f'{digits//m}.{digits%m:0{places}d}'


def certify(p):
    scale = 10**9
    absent = holes(p)
    weights = trial_weights(p, scale)
    p2 = p * p
    full_gap = Q(p + 1, 2 * p)
    exact_pair = None

    for step in range(60):
        r, largest_row_loss = residual(p, absent, weights, scale)
        eps = Q(largest_row_loss, p2)
        gap = full_gap - 4 * eps
        if gap <= 0:
            raise ArithmeticError(f'p={p}: deleted-row estimate gives gap {gap}')

        # The row estimate in §6 controls the correction pointwise, so a
        # positive lower bound on the repaired potential certifies positivity.
        inverse_bound = (1 + 4 * full_gap / gap) / (full_gap - eps)
        max_residual = Q(max(abs(x) for row in r for x in row), p2 * scale)
        positive = Q(min(map(min, weights)), scale) - inverse_bound * max_residual

        # Complete the square. The returned residual uses units p^2 * scale.
        weight_residual = sum(x * y for leg, errors in zip(weights, r)
                              for x, y in zip(leg, errors))
        residual_squared = sum(x * x for row in r for x in row)
        constant = (Q(sum(map(sum, weights)), p * scale)
                    + Q(weight_residual, p**3 * scale**2)
                    + Q(residual_squared, p**5 * scale**2) / gap)
        collision = constant / p**3
        long = p * ((p + 1) // 2)**2 * collision
        if positive > 0 and long < 1:
            full_pair = (p**4 + p2) // 2
            if p * full_pair**2 * collision**3 >= 1 and exact_pair is None:
                exact_pair = max_pair_energy(p, absent)
            pair = exact_pair if exact_pair is not None else full_pair
            short = p * pair**2 * collision**3
            if short < 1:
                return (f'p={p} holes={len(absent)} max_fibre_loss={largest_row_loss} '
                        f'iterations={step} min_potential>{bound_text(positive, 6, False)} '
                        f'p^3c<{bound_text(constant, 8, True)} '
                        f'short<{bound_text(short, 9, True)} '
                        f'long<{bound_text(long, 9, True)} PASS')
        # A Richardson step proposes the next trial. Its residual always
        # lies in the orthogonal complement, including after rounding.
        weights = [[x + round(Q(y, 3 * p2)) for x, y in zip(leg, errors)]
                   for leg, errors in zip(weights, r)]
    raise ArithmeticError(f'p={p}: no certificate after 60 trial vectors')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('first', type=int, nargs='?', default=5)
    args.add_argument('last', type=int, nargs='?', default=251)
    args.add_argument('--jobs', type=int, default=1,
                      help='independent worker processes (default 1)')
    opt = args.parse_args()
    selected = primes(opt.first, opt.last)
    if not selected or opt.jobs < 1:
        args.error('choose a nonempty prime interval and a positive worker count')
    if opt.jobs == 1:
        for prime in selected:
            print(certify(prime), flush=True)
    else:
        with ProcessPoolExecutor(max_workers=opt.jobs) as workers:
            for proof in workers.map(certify, selected, chunksize=1):
                print(proof, flush=True)
