#!/usr/bin/env python3
"""Standalone Exact Rational (`fractions.Fraction`) Verifier for:
   12 H(A, B) + H(A + 3B) <= 9 H(A) + 7 H(B) + 9 H(A + B) <= 25 max(H(A), H(B), H(A+B))
   => H(A + 3B) <= (25 / 13) max(H(A), H(B), H(A+B)) = 1.923076923...
   over EVERY abelian group (selector-free, 2-torsion-free not required)!

Uses the exact same 5-variable unconditioned Markov/copy tree (A, B, C, W, W') as C04b §1:
  - Step 1: C ~ A | B (independent of A given B), so (A, B, C) =^d (C, B, A)
  - Step 2: W ~ B | C (independent of (A, B) given C), so (B, C, W) =^d (W, C, B)
  - Step 3: W' ~ B | C (independent of (A, B, W) given C), so (B, W, W') are i.i.d. given C
Checks exact round-trip Z-module isomorphisms (`inv2=False`, zero division!) and verifies
exact `fractions.Fraction` nonnegativity and normalized exact equality across all 2,139 Z-flats!
"""
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

if not __debug__:
    raise SystemExit("FAIL: run without -O (optimized Python is refused)")

def egcd(a, b):
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0

class ZEch:
    def __init__(self):
        self.rows = {}

    def add(self, v):
        v = {c: x for c, x in enumerate(v) if x} if isinstance(v, tuple) else dict(v)
        while v:
            c = min(v)
            r = self.rows.get(c)
            if r is None:
                if v[c] < 0:
                    v = {k: -x for k, x in v.items()}
                self.rows[c] = v
                return True
            a, b = r[c], v[c]
            if b % a == 0:
                q = b // a
                for k, x in r.items():
                    nv = v.get(k, 0) - q * x
                    if nv: v[k] = nv
                    else: v.pop(k, None)
                continue
            g, x, y = egcd(a, b)
            new = {k: t for k in set(r) | set(v) for t in [x * r.get(k, 0) + y * v.get(k, 0)] if t}
            nv = {k: t for k in set(r) | set(v) for t in [(a // g) * v.get(k, 0) - (b // g) * r.get(k, 0)] if t}
            if new[c] < 0:
                new = {k: -t for k, t in new.items()}
            self.rows[c] = new
            v = nv
        return True

    def contains(self, v):
        v = {c: x for c, x in enumerate(v) if x} if isinstance(v, tuple) else dict(v)
        while v:
            c = min(v)
            r = self.rows.get(c)
            if r is None: return False
            q, rem = divmod(v[c], r[c])
            if rem: return False
            for k, x in r.items():
                nv = v.get(k, 0) - q * x
                if nv: v[k] = nv
                else: v.pop(k, None)
        return True

FORMS = [
    ("A",      (1, 0, 0, 0, 0)),
    ("B",      (0, 1, 0, 0, 0)),
    ("A+B",    (1, 1, 0, 0, 0)),
    ("A+3B",   (1, 3, 0, 0, 0)),
    ("C",      (0, 0, 1, 0, 0)),
    ("C+B",    (0, 1, 1, 0, 0)),
    ("C+3B",   (0, 3, 1, 0, 0)),
    ("W",      (0, 0, 0, 1, 0)),
    ("C+W",    (0, 0, 1, 1, 0)),
    ("C+3W",   (0, 0, 1, 3, 0)),
    ("W-B",    (0, -1, 0, 1, 0)),
    ("W-2B",   (0, -2, 0, 1, 0)),
    ("W-3B",   (0, -3, 0, 1, 0)),
    ("A+W",    (1, 0, 0, 1, 0)),
    ("W'",     (0, 0, 0, 0, 1)),
    ("C+W'",   (0, 0, 1, 0, 1)),
    ("C+3W'",  (0, 0, 1, 0, 3)),
    ("W-W'",   (0, 0, 0, 1, -1)),
    ("W'-B",   (0, -1, 0, 0, 1)),
    ("W'-2B",  (0, -2, 0, 0, 1)),
    ("W-B-W'", (0, -1, 0, 1, -1)),
    ("W-2B-W'",(0, -2, 0, 1, -1)),
]

def main():
    vecs = [v for _, v in FORMS]
    d, m = 5, len(vecs)

    def span_mask(raw_vecs):
        E = ZEch()
        for v in raw_vecs: E.add(v)
        nmask = 0
        for i in range(m):
            if E.contains(vecs[i]): nmask |= 1 << i
        return nmask

    cache = {0: 0}
    def cl(mask):
        if mask in cache: return cache[mask]
        nm = span_mask([vecs[i] for i in range(m) if (mask >> i) & 1])
        cache[mask] = cache[nm] = nm
        return nm

    flats = {0}
    q = [0]
    ja = {}
    while q:
        f = q.pop()
        for i in range(m):
            nf = f if ((f >> i) & 1) else cl(f | (1 << i))
            ja[(f, i)] = nf
            if nf not in flats: flats.add(nf); q.append(nf)
    flats = sorted(flats)
    f_idx = {f: i for i, f in enumerate(flats)}
    nft = len(flats)

    rub_i, rub_j, rub_v, bub, ub_desc = [], [], [], [], []
    req_i, req_j, req_v, beq, eq_desc = [0], [f_idx[0]], [1.0], [0.0], [("H_empty=0",)]
    rub, req = 0, 1
    for nm, idx in [("A", 0), ("B", 1), ("A+B", 2)]:
        rub_i.append(rub); rub_j.append(f_idx[ja[(0, idx)]]); rub_v.append(1.0); bub.append(1.0)
        ub_desc.append(("input", nm))
        rub += 1

    seen = set()
    for f in flats:
        fi = f_idx[f]
        ext = {}
        for i in range(m):
            jf = ja[(f, i)]
            if jf != f and jf not in ext: ext[jf] = i
        exts = sorted(ext.items())
        for ea, _ in exts:
            rub_i.extend([rub, rub]); rub_j.extend([fi, f_idx[ea]]); rub_v.extend([1.0, -1.0]); bub.append(0.0)
            ub_desc.append(("mono", f, ea)); rub += 1
        for ia in range(len(exts)):
            ea, _ = exts[ia]
            for ib in range(ia + 1, len(exts)):
                eb, ab = exts[ib]
                if (ea & eb) in (ea, eb): continue
                eab = ja[(ea, ab)]
                key = (fi, f_idx[ea], f_idx[eb], f_idx[eab])
                if key in seen: continue
                seen.add(key)
                for col, val in [(f_idx[ea], -1.0), (f_idx[eb], -1.0), (f_idx[eab], 1.0), (fi, 1.0)]:
                    rub_i.append(rub); rub_j.append(col); rub_v.append(val)
                bub.append(0.0); ub_desc.append(("submod", f, ea, eb, eab)); rub += 1

    def apply_perm_vec(v, active_coords, perm_map):
        nv = [0] * d
        for c_i in active_coords: nv[perm_map[c_i]] += v[c_i]
        return tuple(nv)

    e0 = (1,0,0,0,0); e1 = (0,1,0,0,0); e2 = (0,0,1,0,0); e3 = (0,0,0,1,0); e4 = (0,0,0,0,1)
    exact_steps = [
        ("Step1_C_given_B", [e1], [e0], [e2], [({0, 1, 2}, {0: 2, 1: 1, 2: 0})]),
        ("Step2_W_given_C", [e2], [e0, e1], [e3], [({1, 2, 3}, {1: 3, 2: 2, 3: 1})]),
        ("Step3_Wp_given_C", [e2], [e0, e1, e3], [e4], [
            ({1, 2, 3, 4}, {1: 4, 2: 2, 3: 3, 4: 1}),
            ({1, 2, 3, 4}, {1: 1, 2: 2, 3: 4, 4: 3}),
        ]),
    ]

    seq = set()
    for sname, cond_cv, old_cv, new_cv, perms in exact_steps:
        mZ = span_mask(cond_cv)
        mOld = span_mask(list(cond_cv) + list(old_cv))
        mNew = span_mask(list(cond_cv) + list(new_cv))
        mAll = span_mask(list(cond_cv) + list(old_cv) + list(new_cv))
        cnt = Counter({f_idx[mOld]: 1, f_idx[mNew]: 1, f_idx[mAll]: -1, f_idx[mZ]: -1})
        for col, val in cnt.items():
            if val: req_i.append(req); req_j.append(col); req_v.append(float(val))
        beq.append(0.0); eq_desc.append(("ci", sname)); req += 1

        for active_coords, perm_map in perms:
            inv_map = {v_c: k_c for k_c, v_c in perm_map.items()}
            act_mask = sum(1 << i for i in range(m) if all(vecs[i][c_i] == 0 for c_i in range(d) if c_i not in active_coords))
            img_single = {i: apply_perm_vec(vecs[i], active_coords, perm_map) for i in range(m) if (act_mask >> i) & 1}
            inv_single = {i: apply_perm_vec(vecs[i], active_coords, inv_map) for i in range(m) if (act_mask >> i) & 1}
            for f in flats:
                sm = f & act_mask
                if sm and cl(sm) == f:
                    cur = 0; bas_s = []
                    for i in range(m):
                        if ((sm >> i) & 1) and not ((cur >> i) & 1):
                            bas_s.append(i); cur = ja[(cur, i)]
                            if cur == f: break
                    ft = span_mask([img_single[i] for i in bas_s])
                    ft_act = ft & act_mask
                    if ft_act and cl(ft_act) == ft:
                        cur2 = 0; bas_t = []
                        for j in range(m):
                            if ((ft_act >> j) & 1) and not ((cur2 >> j) & 1):
                                bas_t.append(j); cur2 = ja[(cur2, j)]
                                if cur2 == ft: break
                        if span_mask([inv_single[j] for j in bas_t]) == f:
                            i1, i2 = f_idx[f], f_idx[ft]
                            if i1 != i2 and (min(i1, i2), max(i1, i2)) not in seq:
                                seq.add((min(i1, i2), max(i1, i2)))
                                req_i.extend([req, req]); req_j.extend([i1, i2]); req_v.extend([1.0, -1.0])
                                beq.append(0.0); eq_desc.append(("sym", sname, perm_map, f, ft)); req += 1

    Aub = csc_matrix((rub_v, (rub_i, rub_j)), shape=(rub, nft))
    Aeq = csc_matrix((req_v, (req_i, req_j)), shape=(req, nft))
    ab_flat = span_mask([vecs[0], vecs[1]])
    t_flat = ja[(0, 3)]

    c = np.zeros(nft)
    c[f_idx[t_flat]] = -1.0
    c[f_idx[ab_flat]] = -12.0
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
    if not res.success:
        raise SystemExit(f"FAIL: HiGHS LP solve failed: {res.message}")

    y_ub = [Q(max(0.0, -v)).limit_denominator(100000) for v in res.ineqlin.marginals]
    y_eq = [Q(-v).limit_denominator(100000) for v in res.eqlin.marginals]
    if any(v < 0 for v in y_ub):
        raise SystemExit("FAIL: negative inequality dual multiplier")

    col_sum = [Q(0) for _ in range(nft)]
    for r_i, c_j, v in zip(rub_i, rub_j, rub_v):
        if y_ub[r_i]: col_sum[c_j] += y_ub[r_i] * int(round(v))
    for r_i, c_j, v in zip(req_i, req_j, req_v):
        if y_eq[r_i]: col_sum[c_j] += y_eq[r_i] * int(round(v))

    # Normalize using the H(empty) = 0 equality row (row 0 of Aeq) so every flat column matches identically.
    empty_col = f_idx[0]
    col_sum[empty_col] -= col_sum[empty_col]

    if nft != 2139:
        raise SystemExit(f"FAIL: expected 2139 Z-flats, got {nft}")
    for j in range(nft):
        req_val = Q(12) if j == f_idx[ab_flat] else (Q(1) if j == f_idx[t_flat] else Q(0))
        if col_sum[j] != req_val:
            raise SystemExit(f"FAIL: Flat {j} residual mismatch: {col_sum[j]} != {req_val}")

    if (y_ub[0], y_ub[1], y_ub[2]) != (Q(9), Q(7), Q(9)):
        raise SystemExit(f"FAIL: unexpected input weights {(y_ub[0], y_ub[1], y_ub[2])}")
    print(f"EXACT FRACTION VERIFICATION PASSED (exact normalized equality across all {nft:,} Z-flats):")
    print("  12 H(A, B) + H(A + 3B) <= 9 H(A) + 7 H(B) + 9 H(A + B)")
    print("  => 13 H(A + 3B) <= 25 max(H(A), H(B), H(A + B))  [25/13 = 1.923076923...]")

if __name__ == "__main__":
    main()
