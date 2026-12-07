"""Standard-library checks for C01 (linear rank surcharge) and C02 (11/6 prime dichotomy).

Uses only Python 3.9+ standard library (fractions, itertools, math).
Run with assertions enabled (without -O).
"""
from fractions import Fraction as F
from itertools import product
import math


def rref_basis_mod_p(rows, p):
    """Return RREF basis rows of the F_p-span of `rows`."""
    mat = [list(r) for r in rows if any(x % p for x in r)]
    if not mat:
        return ()
    ncols = len(mat[0])
    out = []
    col = 0
    for r in range(len(mat)):
        while col < ncols:
            piv = next((i for i in range(len(out), len(mat)) if mat[i][col] % p != 0), None)
            if piv is not None:
                break
            col += 1
        if col >= ncols:
            break
        mat[len(out)], mat[piv] = mat[piv], mat[len(out)]
        inv = pow(mat[len(out)][col] % p, -1, p)
        mat[len(out)] = [(x * inv) % p for x in mat[len(out)]]
        for i in range(len(mat)):
            if i != len(out) and mat[i][col] % p != 0:
                fac = mat[i][col] % p
                mat[i] = [(mat[i][c] - fac * mat[len(out)][c]) % p for c in range(ncols)]
        out.append(tuple(mat[len(out)]))
        col += 1
    return tuple(out)


def enumerate_subspaces_f_p(dim_ambient, p):
    """Directly generate all RREF subspaces of F_p^{dim_ambient} via Schubert cells."""
    from itertools import combinations
    subspaces = [()]
    for h in range(1, dim_ambient + 1):
        for pivs in combinations(range(dim_ambient), h):
            piv_set = set(pivs)
            free_positions = [
                (r, c)
                for r, pc in enumerate(pivs)
                for c in range(pc + 1, dim_ambient)
                if c not in piv_set
            ]
            for vals in product(range(p), repeat=len(free_positions)):
                mat = [[0] * dim_ambient for _ in range(h)]
                for r, pc in enumerate(pivs):
                    mat[r][pc] = 1
                for (r, c), v in zip(free_positions, vals):
                    mat[r][c] = v
                subspaces.append(tuple(tuple(row) for row in mat))
    return subspaces


def admissible_surcharge(h, n, r_tuple):
    k = len(r_tuple)
    if any(r < 0 or r > min(h, n) for r in r_tuple):
        return False
    return all(sum(r_tuple) - r_m >= h + (k - 3) * r_m for r_m in r_tuple)


def check_c01_exhaustive_and_constructive():
    # 1. Exhaustive check over F_5, n = 2 (ambient F_5^4, 1120 subspaces) at k = 4 and k = 5.
    p, n = 5, 2
    subs = enumerate_subspaces_f_p(2 * n, p)
    assert len(subs) == 1120, len(subs)
    for k in (4, 5):
        observed = set()
        for basis in subs:
            h = len(basis)
            ranks = []
            for a in range(k):
                proj_rows = [tuple((w[i] + a * w[n + i]) % p for i in range(n)) for w in basis]
                ranks.append(len(rref_basis_mod_p(proj_rows, p)))
            observed.add((h, tuple(ranks)))
        expected = {
            (h, rt)
            for h in range(2 * n + 1)
            for rt in product(range(n + 1), repeat=k)
            if admissible_surcharge(h, n, rt)
        }
        assert observed == expected, (k, observed ^ expected)

    # 2. Projective boundary check over F_3 at k = q + 1 = 4, n = 1:
    # Necessity holds for all subspaces, while h = n = 1, r = (1, 1, 1, 1) is admissible
    # yet unrealized because all 4 lines in F_3^2 are kernels of {x, x+d, x+2d, d}.
    subs_f3 = enumerate_subspaces_f_p(2, 3)
    forms_f3 = [(1, 0), (1, 1), (1, 2), (0, 1)]
    obs_f3 = set()
    for basis in subs_f3:
        h = len(basis)
        rt = tuple(
            len(rref_basis_mod_p([((lam * w[0] + mu * w[1]) % 3,) for w in basis], 3))
            for lam, mu in forms_f3
        )
        assert admissible_surcharge(h, 1, rt), (h, rt)
        obs_f3.add((h, rt))
    assert admissible_surcharge(1, 1, (1, 1, 1, 1))
    assert (1, (1, 1, 1, 1)) not in obs_f3

    # 3. Constructive sufficiency check in F_7^n across all admissible tuples up to n=4, k=6.
    p = 7
    tested = 0
    for n in range(1, 5):
        for k in range(3, 7):
            for h in range(2 * n + 1):
                for rt in product(range(min(h, n) + 1), repeat=k):
                    if not admissible_surcharge(h, n, rt):
                        continue
                    tested += 1
                    rmax = max(rt)
                    m_idx = rt.index(rmax)
                    d = [h - r for r in rt]
                    dmin = d[m_idx]
                    c = dmin
                    g = [dj - dmin for dj in d]
                    f = h - 2 * c - sum(g)
                    assert f >= 0 and c + sum(g) + f == rmax <= n
                    basis_vecs = []
                    coord = 0
                    for _ in range(c):
                        v1 = [0] * (2 * n); v1[coord] = 1
                        v2 = [0] * (2 * n); v2[n + coord] = 1
                        basis_vecs.extend([v1, v2])
                        coord += 1
                    for j, gj in enumerate(g):
                        for _ in range(gj):
                            vj = [0] * (2 * n)
                            vj[coord] = (-j) % p
                            vj[n + coord] = 1
                            basis_vecs.append(vj)
                            coord += 1
                    for _ in range(f):
                        vf = [0] * (2 * n); vf[coord] = 1
                        basis_vecs.append(vf)
                        coord += 1
                    assert len(rref_basis_mod_p(basis_vecs, p)) == h
                    for j in range(k):
                        proj = [tuple((w[i] + j * w[n + i]) % p for i in range(n)) for w in basis_vecs]
                        assert len(rref_basis_mod_p(proj, p)) == rt[j]
    print(f"C01 PASS: exhaustive F_5^4 (1120 subspaces, k=4,5), F_3 projective boundary, "
          f"and {tested} constructive block realizations over F_7.")


def ln_bounds_pure_fraction(x):
    """Outward rational bounds on ln(x) for positive Fraction x."""
    x = F(x)
    assert x > 0
    if x == 1:
        return F(0), F(0)

    def unit_ln(y):
        u = (y - 1) / (y + 1)
        v = u * u
        lo = 2 * sum(u * (v**k) / (2 * k + 1) for k in range(12))
        hi = lo + 2 * u * (v**12) / (25 * (1 - v))
        return lo, hi

    ln2_lo, ln2_hi = unit_ln(F(2))

    def int_ln(m):
        if m == 1:
            return F(0), F(0)
        k = m.bit_length() - 1
        lo, hi = unit_ln(F(m, 1 << k))
        return lo + k * ln2_lo, hi + k * ln2_hi

    a, b = int_ln(x.numerator)
    c, d = int_ln(x.denominator)
    return a - d, b - c


def check_c02_dichotomy():
    # 1. Exact linear substitutions in F_5 and F_7 for every (x, d).
    for x, d in product(range(5), repeat=2):
        a0, a1, a2, a3 = x, (x + d) % 5, (x + 2 * d) % 5, (x + 3 * d) % 5
        u, v = (3 * a1) % 5, a2
        assert (u + v) % 5 == (-a0) % 5 and (u - v) % 5 == (2 * a3) % 5
    for x, d in product(range(7), repeat=2):
        a0, a1, a2, a3 = x, (x + d) % 7, (x + 2 * d) % 7, (x + 3 * d) % 7
        u, v = a0, (5 * a1) % 7
        assert (u + v) % 7 == (-a2) % 7 and (u - v) % 7 == (3 * a3) % 7

    # 2. Exact support bijection & copy-entropy check on 2-torsion group (Z/4Z)^2 and F_5^2.
    for mod in (4, 5):
        elems = list(product(range(mod), repeat=2))
        add = lambda u, v: ((u[0] + v[0]) % mod, (u[1] + v[1]) % mod)
        sub = lambda u, v: ((u[0] - v[0]) % mod, (u[1] - v[1]) % mod)
        # Difference-injective support with non-uniform exact weights
        supp = []
        for idx, delta in enumerate(elems):
            v = elems[(3 * idx + 1) % len(elems)]
            u = add(delta, v)
            supp.append(((u, v), idx + 1))
        tot = sum(w for _, w in supp)
        p_uv = {pair: F(w, tot) for pair, w in supp}
        p_u = {}
        for (u, _), pr in p_uv.items():
            p_u[u] = p_u.get(u, F(0)) + pr
        p_abc = {}
        for (a, b), p1 in p_uv.items():
            for (a2, c), p2 in p_uv.items():
                if a == a2:
                    p_abc[(a, b, c)] = p_abc.get((a, b, c), F(0)) + p1 * p2 / p_u[a]
        p_bc = {}
        for (a, b, c), pr in p_abc.items():
            p_bc[(b, c)] = p_bc.get((b, c), F(0)) + pr
        p_abcd = {}
        for (a, b, c), p1 in p_abc.items():
            for (d, b2, c2), p2 in p_abc.items():
                if b == b2 and c == c2:
                    p_abcd[(a, b, c, d)] = p_abcd.get((a, b, c, d), F(0)) + p1 * p2 / p_bc[(b, c)]
        p_sc = {}
        for (a, b, c), pr in p_abc.items():
            s = add(a, b)
            p_sc[(s, c)] = p_sc.get((s, c), F(0)) + pr
        p_abcde = {}
        for (a, b, c, d), p1 in p_abcd.items():
            s = add(a, b)
            for (e, f, c2), p2 in p_abc.items():
                if c == c2 and add(e, f) == s:
                    p_abcde[(a, b, c, d, e)] = p_abcde.get((a, b, c, d, e), F(0)) + p1 * p2 / p_sc[(s, c)]
        assert sum(p_abcde.values()) == 1
        # Verify exact support bijection (a, b, c, d, e) <-> (a, d+b, a+b-e, e+c)
        w_map = {}
        for (a, b, c, d, e), pr in p_abcde.items():
            w_tup = (a, add(d, b), sub(add(a, b), e), add(e, c))
            assert w_tup not in w_map, "Reconstruction failed injectivity!"
            w_map[w_tup] = pr
            assert sub(add(w_tup[1], w_tup[0]), add(w_tup[2], w_tup[3])) == sub(d, c)
        assert len(w_map) == len(p_abcde)

    # 3. Seven-row witness in Z and mod p: exact integer inequality and rational enclosures.
    rows = [
        (0, 0, 0, 0),
        (2, 1, 0, -1),
        (-2, -1, 0, 1),
        (0, 1, 2, 3),
        (0, -1, -2, -3),
        (2, 0, -2, -4),
        (-2, 0, 2, 4),
    ]
    for r in rows:
        assert r[1] - r[0] == r[2] - r[1] == r[3] - r[2]
    a3_vals = [r[3] for r in rows]
    assert len(set(a3_vals)) == 7 and max(a3_vals) - min(a3_vals) == 8
    assert (5**55) * (2**44) > 3**108

    # Certify both q = 1/9 (> 1.840171) and q = 3/28 (> 1.840464) via pure-Fraction ln bounds.
    for q_val, target_floor in ((F(1, 9), F("1.840171")), (F(3, 28), F("1.840464"))):
        p0 = 1 - 6 * q_val
        c0 = p0 + 2 * q_val
        c1 = 2 * q_val
        h3_lo = -p0 * ln_bounds_pure_fraction(p0)[1] - 6 * q_val * ln_bounds_pure_fraction(q_val)[1]
        h0_hi = -c0 * ln_bounds_pure_fraction(c0)[0] - 2 * c1 * ln_bounds_pure_fraction(c1)[0]
        ratio_lo = h3_lo / h0_hi
        assert ratio_lo > target_floor > F(11, 6)
        for p in (11, 13, 17, 19, 23, 101):
            assert len({r[3] % p for r in rows}) == 7
            for col in range(3):
                buckets = {}
                weights = [p0] + [q_val] * 6
                for w, r in zip(weights, rows):
                    buckets[r[col] % p] = buckets.get(r[col] % p, F(0)) + w
                assert sorted(buckets.values()) == sorted([c1, c1, c0])

    # Check mod-5 and mod-7 collision value (~1.53056659 at q = 1/9).
    for p in (5, 7):
        weights = [F(3, 9)] + [F(1, 9)] * 6
        b3 = {}
        for w, r in zip(weights, rows):
            b3[r[3] % p] = b3.get(r[3] % p, F(0)) + w
        h3 = sum(-float(v) * math.log(float(v)) for v in b3.values())
        h0 = -5 / 9 * math.log(5 / 9) - 4 / 9 * math.log(2 / 9)
        assert abs(h3 / h0 - 1.5305665902) < 1e-9

    print("C02 PASS: F_5/F_7 reductions, exact (Z/4Z)^2 & F_5^2 reconstruction bijection, "
          "50000^11 > 3^108, and pure-Fraction ratio > 1.840464 for all p >= 11.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    check_c01_exhaustive_and_constructive()
    check_c02_dichotomy()


if __name__ == "__main__":
    main()
