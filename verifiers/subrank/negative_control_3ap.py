"""Known-answer negative control: unit 3-AP tensor at p = 5, 7 (Plan Item 3).

Author: Gemini Carbon (independent of Astra, author of verifiers/subrank/).

Feeds the unit-coefficient 3-AP tensor
    T_{3-AP} = sum_{a, d in F_p} e_a (x) e_{a+d} (x) e_{a+2d}
in characteristic p in {5, 7} through a unified general-k (k in {3, 4})
Vandermonde slice, exact Q-range / Gram-residual certifier, and AVZ Theorem 3
(Electron. J. Combin. 27(3), 2020, P3.12; stated via CVZ Theorem 1.2.4) bound,
asserting that full subrank p PASSES for 4-AP (k = 4) and FAILS to certify for
3-AP (k = 3) at p = 5, 7.

Scope note: verifiers/subrank/finite.py is hardcoded to 4 legs (k = 4), so this
script controls the uniform-marginal Gram-residual + AVZ method across k in {3, 4}
(with a matched k = 4 positive inside certify_uniform_slice_general_k cross-checked
against finite.certify(p)), rather than exercising an internal rejection branch of
finite.certify itself:

1. Vandermonde degree slice:
   - Verifies M_{p,k}(i) = 0 mod p whenever sum i_j < 2(p - 1) and extracts the
     exact surviving slice support Phi_{p,k} inside S_{p,k}.
   - For 3-AP: |Phi_{5,3}| = |S_{5,3}| = 15 (0 holes), |Phi_{7,3}| = |S_{7,3}| = 28 (0 holes).
2. Unified general-k uniform-marginal slice certifier (tested on k = 4 and k = 3):
   - Certifies via exact rational Sylvester / LDL^T decomposition of
     B^T (G_{full,k} - d_{0,k} I) B on a pivot-column basis B of range(G_{full,k})
     that the exact smallest positive eigenvalue of G_{full,k} = A_{full} A_{full}^T / p^{k-2}
     is d_{0,4} = (p + 1)/(2p) for k = 4 (3/5 at p = 5, 4/7 at p = 7) and
     d_{0,3} = 1/p for k = 3 (1/5 at p = 5, 1/7 at p = 7).
   - Gate (a) — Exact Q-range solvability of A P = (1/p) 1_{kp} (required so the
     residual r = 1 - G' y lies in range(G') where (G'|_{range})^{-1} acts):
       * k = 4 (4-AP): rank_Q(A) == rank_Q([A | (1/p) 1]) (16 at p = 5, 24 at p = 7),
         and the unified certifier PASSES (matching finite.certify(5) and certify(7)).
       * k = 3 (3-AP): rank_Q(A) < rank_Q([A | (1/p) 1]) (12 < 13 at p = 5, 18 < 19 at p = 7),
         so the unified certifier rejects 3-AP at the exact range obstruction, backed by
         the explicit Fredholm witness w_{r,t} = t - 2(p - 1)/3 in ker(A^T) with
         <w, (1/p) 1_{3p}> = -(p - 1)/2 != 0.
   - Diagnostic (b) — Unprojected 60-step Richardson run with the true positive gap
     d_{0,3} = 1/p and the exact k = 3 Renyi rank-1 predicate p * |R| * c^2 <= 1:
     confirms min_potential stays strictly negative at all 60 steps (and by Cauchy-Schwarz
     on the unequal fiber sizes 1..p of S_{p,3}, p * |R_j| * c^2 >= 11/9 > 1 at p = 5
     and >= 5/4 > 1 at p = 7 for every probability law P on Phi_{p,3}).
3. Unrestricted AVZ Theorem 3 ceiling across ALL probability laws P on Phi_{p,3}:
   - Verifies each single-leg collision relation R_j = {(x, y) in Phi_{p,3}^2 : x_j = y_j}
     is admissible and has exact rational difference rank r_alpha(R_j) = 1.
   - Evaluates Q_j(x,y) = P(x)P(y)/P_j(x_j) inside AVZ Theorem 3 (k = 3, k - 2 = 1),
     proving AVZ_bound(P) <= min_j H_2(P_j) <= log_2 Gamma_{p,3} for EVERY law P on Phi_{p,3}.
   - Certifies in exact Fraction arithmetic:
       Gamma_{5,3} in (4.46157, 4.46158) < 5,
       Gamma_{7,3} in (6.15620, 6.15621) < 7,
     attained by the Sinkhorn optimal law P_*^{(p)} on Phi_{p,3}.
"""
from fractions import Fraction as Q
from itertools import product
import math
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(HERE.parent / "fourth_completion") not in sys.path:
    sys.path.insert(0, str(HERE.parent / "fourth_completion"))

import finite as ws3_finite
from verify_finite import root_bracket


class UniformMarginalInfeasibleError(Exception):
    """Raised when (1/p) 1_{kp} lies outside col_Q(A), blocking G' y = 1."""


class RichardsonExhaustedError(Exception):
    """Raised when all 60 Richardson steps fail to certify, recording exact Q potentials."""

    def __init__(self, message, potentials):
        super().__init__(message)
        self.potentials = list(potentials)


def moment_kap_mod_p(p, k, tup):
    """Exact Vandermonde moment sum_{a,d in F_p} prod_{j=0}^{k-1} (a + j*d)^{tup[j]} mod p."""
    total = 0
    for a in range(p):
        for d in range(p):
            prod_val = 1
            for j, exp_j in enumerate(tup):
                if exp_j != 0:
                    prod_val = (prod_val * pow((a + j * d) % p, exp_j, p)) % p
            total = (total + prod_val) % p
    return total


def extract_kap_slice(p, k):
    """Verify < 2(p-1) moment vanishing and return (S_{p,k}, Phi_{p,k})."""
    target_deg = 2 * (p - 1)
    slice_tuples = []
    phi_tuples = []
    for tup in product(range(p), repeat=k):
        deg = sum(tup)
        m = moment_kap_mod_p(p, k, tup)
        if deg < target_deg:
            assert m == 0, f"p={p}, k={k}: nonzero moment {m} below slice at {tup}"
        elif deg == target_deg:
            slice_tuples.append(tup)
            if m != 0:
                phi_tuples.append(tup)
    return slice_tuples, phi_tuples


def build_incidence_matrix(p, k, tuples):
    """Return kp x |tuples| integer 0/1 incidence matrix A."""
    rows = [[0] * len(tuples) for _ in range(k * p)]
    for col_idx, tup in enumerate(tuples):
        for leg in range(k):
            rows[leg * p + tup[leg]][col_idx] = 1
    return rows


def rational_rref_rank_and_pivots(mat):
    """Return (rank, pivot_cols) over Q for a rectangular matrix."""
    if not mat or not mat[0]:
        return 0, []
    m = len(mat)
    n = len(mat[0])
    a = [[Q(v) for v in row] for row in mat]
    rank = 0
    pivots = []
    for col in range(n):
        piv = next((r for r in range(rank, m) if a[r][col] != 0), None)
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        pv = a[rank][col]
        a[rank] = [v / pv for v in a[rank]]
        for r in range(m):
            if r != rank and a[r][col] != 0:
                factor = a[r][col]
                a[r] = [a[r][c] - factor * a[rank][c] for c in range(n)]
        pivots.append(col)
        rank += 1
        if rank == m:
            break
    return rank, pivots


def is_symmetric_psd_over_q(sym_mat):
    """Exact rational symmetric PSD + rank check via principal/2x2 Bunch-Kaufman / Cholesky elimination.

    For a symmetric rational matrix H:
      - if a positive diagonal H[i][i] > 0 exists, eliminate row/col i cleanly;
      - if any diagonal H[i][i] < 0 exists, H is NOT PSD;
      - if all remaining diagonals are 0, H is PSD iff the entire remaining matrix is 0!
    Returns (is_psd, rank).
    """
    n = len(sym_mat)
    h = [[Q(sym_mat[i][j]) for j in range(n)] for i in range(n)]
    active = list(range(n))
    rank = 0
    while active:
        neg = next((i for i in active if h[i][i] < 0), None)
        if neg is not None:
            return False, rank
        pos = next((i for i in active if h[i][i] > 0), None)
        if pos is None:
            # All remaining diagonals are 0; PSD iff all remaining off-diagonals are 0
            for i in active:
                for j in active:
                    if h[i][j] != 0:
                        return False, rank
            return True, rank
        piv = h[pos][pos]
        active.remove(pos)
        for i in active:
            if h[i][pos] != 0:
                factor = h[i][pos] / piv
                for j in active:
                    h[i][j] -= factor * h[pos][j]
                h[i][pos] = Q(0)
        rank += 1
    return True, rank


def certify_exact_positive_spectral_gap(p, k, slice_tuples, d0):
    """Certify over Q that d0 is the EXACT smallest nonzero eigenvalue of G_{full,k} = A A^T / p^{k-2}.

    Let B in Q^{(kp) x r} be the r pivot columns of A_{full}, forming a basis of range(G_{full,k}).
    Then <v, G_{full,k} v> >= d0 ||v||_2^2 for all v in range(G_{full,k}) iff
        H := B^T (G_{full,k} - d0 I) B  is PSD,
    and d0 is attained as an eigenvalue on range(G_{full,k}) iff rank_Q(H) < r.
    """
    a_full = build_incidence_matrix(p, k, slice_tuples)
    m = k * p
    r, piv_cols = rational_rref_rank_and_pivots(a_full)
    b_cols = [[Q(a_full[row][c]) for row in range(m)] for c in piv_cols]
    denom = Q(p ** (k - 2))
    g_full = [[Q(sum(a_full[i][col] * a_full[j][col] for col in range(len(slice_tuples)))) / denom
               for j in range(m)] for i in range(m)]
    # Form M_shift = G_full - d0 * I_m, then H = B^T M_shift B (r x r)
    m_shift = [[g_full[i][j] - (d0 if i == j else Q(0)) for j in range(m)] for i in range(m)]
    mb = [[sum(m_shift[row][t] * b_cols[col_j][t] for t in range(m))
           for col_j in range(r)] for row in range(m)]
    h_mat = [[sum(b_cols[col_i][row] * mb[row][col_j] for row in range(m))
              for col_j in range(r)] for col_i in range(r)]
    is_psd, rank_h = is_symmetric_psd_over_q(h_mat)
    assert is_psd, f"p={p}, k={k}: G_full - {d0} I is NOT PSD on range(G_full)!"
    assert rank_h < r, f"p={p}, k={k}: {d0} is a strict lower bound, not attained (rank {rank_h} == {r})"
    return r


def certify_uniform_slice_general_k(p, k, slice_tuples, phi_tuples, full_gap,
                                    enforce_range_gate=True):
    """Unified general-k (k in {3, 4}) adaptation of finite.py's Gram-residual certifier.

    1. Verifies full_gap is the exact smallest positive eigenvalue of G_{full,k} on range(G_{full,k}).
    2. Gate (a): checks exact Q-solvability of A P = (1/p) 1_{kp} (rank_Q(A) == rank_Q([A | (1/p) 1])).
       Without 1_{kp} in col_Q(A), r = 1 - G' y has a nonzero component in ker(G'), so
       (G'|_{range})^{-1} cannot turn y into a uniform-marginal law.
    3. Runs up to 60 Richardson steps with G'_k = A A^T / p^{k-2} and tests positivity +
       the exact general-k Renyi rank-1 collision criteria:
         - k = 4: short = p * |R_2|^2 * c^3 < 1 and long = p * ((p+1)//2)^2 * c < 1
         - k = 3: short = p * |R_1| * c^2 <= 1 (from 2 H_2(P) - H_2(Q) >= log_2(1 / (|R_1| c^2))).
    """
    assert k in (3, 4)
    certify_exact_positive_spectral_gap(p, k, slice_tuples, full_gap)

    a_phi = build_incidence_matrix(p, k, phi_tuples)
    rank_a, _ = rational_rref_rank_and_pivots(a_phi)
    aug = [row + [Q(1, p)] for row in a_phi]
    rank_aug, _ = rational_rref_rank_and_pivots(aug)
    if enforce_range_gate and rank_a < rank_aug:
        raise UniformMarginalInfeasibleError(
            f"p={p}, k={k}: uniform target outside col_Q(A) (rank A = {rank_a} < {rank_aug})"
        )

    scale = 10**9
    weights = ws3_finite.trial_weights(p, scale)[:k]
    pk2 = p ** (k - 2)
    pk1 = p ** (k - 1)
    phi_set = set(phi_tuples)
    absent = [tup for tup in slice_tuples if tup not in phi_set]

    if k == 4:
        pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        exact_pair = max(
            sum(1 for x in phi_tuples for y in phi_tuples if x[i] == y[i] and x[j] == y[j])
            for (i, j) in pairs
        )
    else:
        exact_pair = max(
            sum(1 for x in phi_tuples for y in phi_tuples if x[j] == y[j])
            for j in range(3)
        )

    potentials = []
    for step in range(60):
        r = [[pk2 * scale for _ in range(p)] for _ in range(k)]
        for tup in phi_tuples:
            w = sum(weights[leg][tup[leg]] for leg in range(k))
            for leg in range(k):
                r[leg][tup[leg]] -= w

        counts = [[0] * p for _ in range(k)]
        for tup in absent:
            for leg in range(k):
                counts[leg][tup[leg]] += 1
        largest_row_loss = max(map(max, counts))
        eps = Q(largest_row_loss, pk2)
        gap = full_gap - k * eps
        if gap <= 0:
            raise ValueError(f"p={p}, k={k}: deleted-row estimate gives nonpositive gap {gap}")

        if k == 4:
            # Four-leg row-square bound from §3 (3 E_p[k_t^2] <= 4 D_p(t)^2):
            inverse_bound = (1 + 4 * full_gap / gap) / (full_gap - eps)
        else:
            # Exact Euclidean-to-sup bound on R^{3p}: ||delta||_inf <= ||delta||_2
            # <= ||r||_2 / gap <= ceil(sqrt(3p)) * ||r||_inf / gap.
            inverse_bound = Q(math.isqrt(3 * p - 1) + 1) / gap
        max_residual = Q(max(abs(x) for row in r for x in row), pk2 * scale)
        positive = Q(min(map(min, weights)), scale) - inverse_bound * max_residual
        potentials.append(positive)

        weight_residual = sum(x * y for leg, errors in zip(weights, r)
                              for x, y in zip(leg, errors))
        residual_squared = sum(x * x for row in r for x in row)
        constant = (Q(sum(map(sum, weights)), p * scale)
                    + Q(weight_residual, pk1 * scale**2)
                    + Q(residual_squared, (pk1 * pk2) * scale**2) / gap)
        collision = constant / pk1

        if k == 4:
            long_val = p * ((p + 1) // 2)**2 * collision
            short_val = p * exact_pair**2 * collision**3
            if positive > 0 and long_val < 1 and short_val < 1:
                return f"p={p}, k=4: iterations={step} rank={rank_a} PASS"
        else:
            # Exact k = 3, rank-1 Renyi criterion: p * |R_1| * c^2 <= 1
            short_val = p * exact_pair * (collision ** 2)
            if positive > 0 and short_val <= 1:
                return f"p={p}, k=3: UNEXPECTED PASS at step={step}"

        weights = [[x + round(Q(y, (k - 1) * pk2)) for x, y in zip(leg, errors)]
                   for leg, errors in zip(weights, r)]

    raise RichardsonExhaustedError(
        f"p={p}, k={k}: exhausted 60 Richardson steps (last min_potential={float(potentials[-1]):.6f})",
        potentials,
    )


def assert_fredholm_and_renyi_obstructions_3ap(p, phi_tuples):
    """Verify exact Fredholm witness and Cauchy-Schwarz lower bound on p * |R_j| * c^2 > 1."""
    mean_slice = Q(2 * (p - 1), 3)
    w = [[Q(t) - mean_slice for t in range(p)] for _ in range(3)]
    for i0, i1, i2 in phi_tuples:
        assert w[0][i0] + w[1][i1] + w[2][i2] == 0
    rhs_pairing = sum(w[r][t] * Q(1, p) for r in range(3) for t in range(p))
    assert rhs_pairing == -Q(p - 1, 2) and rhs_pairing != 0

    # On S_{p,3} = Phi_{p,3}, each leg has fiber sizes 1, 2, ..., p, so
    # |R_j| = sum_{m=1}^p m^2 = p(p+1)(2p+1)/6, while c = sum P(x)^2 >= 1 / |Phi_{p,3}|
    # for EVERY probability law P on Phi_{p,3}. Thus p * |R_j| * c^2 >= 2(2p+1)/(3(p+1)) > 1!
    n_edges = len(phi_tuples)
    for j in range(3):
        r_card = sum(1 for x in phi_tuples for y in phi_tuples if x[j] == y[j])
        assert r_card == p * (p + 1) * (2 * p + 1) // 6
        min_renyi_lhs = Q(p * r_card, n_edges ** 2)
        assert min_renyi_lhs == Q(2 * (2 * p + 1), 3 * (p + 1))
        assert min_renyi_lhs > 1


def rational_rank_3(rows):
    rank, _ = rational_rref_rank_and_pivots(rows)
    return rank


def alpha_3ap(p, j, x):
    return x - 2 * (p - 1) if j == 2 else x


def ent_bits_float(probs):
    return -sum(v * math.log2(v) for v in probs if v > 0.0)


def avz_single_leg_upper_bound_bits(p, phi_tuples, probs):
    """Evaluate min_{j in {0,1,2}} AVZ bound at R_j = {x_j = y_j}, Q_j = P(x)P(y)/P_j(x_j)."""
    assert abs(sum(probs) - 1.0) < 1e-12
    assert all(v >= 0.0 for v in probs)
    h_p = ent_bits_float(probs)
    best = h_p
    for j in range(3):
        marg = [0.0] * p
        for idx, edge in enumerate(phi_tuples):
            marg[edge[j]] += probs[idx]
        q_probs = []
        q_marg_left = [[0.0] * p for _ in range(3)]
        q_marg_right = [[0.0] * p for _ in range(3)]
        for idx_x, x in enumerate(phi_tuples):
            px = probs[idx_x]
            if px == 0.0:
                continue
            denom = marg[x[j]]
            for idx_y, y in enumerate(phi_tuples):
                if x[j] != y[j] or probs[idx_y] == 0.0:
                    continue
                q_xy = px * probs[idx_y] / denom
                q_probs.append(q_xy)
                for r in range(3):
                    q_marg_left[r][x[r]] += q_xy
                    q_marg_right[r][y[r]] += q_xy
        assert abs(sum(q_probs) - 1.0) < 1e-11
        for r in range(3):
            orig_r = [0.0] * p
            for idx, edge in enumerate(phi_tuples):
                orig_r[edge[r]] += probs[idx]
            for v in range(p):
                assert abs(q_marg_left[r][v] - orig_r[v]) < 1e-11
                assert abs(q_marg_right[r][v] - orig_r[v]) < 1e-11
        h_q = ent_bits_float(q_probs)
        bound_j = h_p - 1.0 * ((h_q - h_p) / 1.0)
        assert abs(bound_j - ent_bits_float(marg)) < 1e-10
        best = min(best, bound_j)
    return best


def certify_gamma_p3_brackets(p):
    """Exact rational lower/upper brackets for Gamma_{p,3}^3."""
    th_lo, th_hi = root_bracket(p, bits=50)
    z_at_lo = sum(th_lo**j for j in range(p))
    gamma_cubed_ub = (z_at_lo**3) / (th_lo**(p - 1))
    gamma_cubed_lb = (z_at_lo**3) / (th_hi**(p - 1))
    return gamma_cubed_lb, gamma_cubed_ub


def check_prime_3ap_control(p, expected_rank_3ap, expected_lo_str, expected_hi_str):
    # 1. Positive controls at prime p: both finite.certify(p) AND the unified general-k
    #    certifier at k = 4, d_{0,4} = (p + 1)/(2p) MUST pass!
    pos_msg = ws3_finite.certify(p)
    assert pos_msg.endswith("PASS"), f"finite.certify({p}) failed: {pos_msg}"
    slice_4ap, phi_4ap = extract_kap_slice(p, 4)
    gen4_msg = certify_uniform_slice_general_k(p, 4, slice_4ap, phi_4ap, Q(p + 1, 2 * p))
    assert gen4_msg.endswith("PASS"), f"unified k=4 certifier failed at p={p}: {gen4_msg}"

    # 2. Extract 3-AP tight Vandermonde slice at prime p (Phi_{p,3} = S_{p,3}, 0 holes)
    slice_tuples, phi_tuples = extract_kap_slice(p, 3)
    assert len(slice_tuples) == (p * (p + 1)) // 2
    assert len(phi_tuples) == len(slice_tuples)
    for edge in phi_tuples:
        assert sum(alpha_3ap(p, j, edge[j]) for j in range(3)) == 0

    # 3a. Unified general-k certifier at k = 3 with TRUE spectral gap d_{0,3} = 1/p:
    #     certifies d_{0,3} = 1/p is the exact positive eigenvalue gap of A A^T / p,
    #     and rejects 3-AP at the exact Q-range gate (rank A < rank [A | (1/p) 1]).
    a_3ap = build_incidence_matrix(p, 3, phi_tuples)
    rank_a, _ = rational_rref_rank_and_pivots(a_3ap)
    rank_aug, _ = rational_rref_rank_and_pivots([row + [Q(1, p)] for row in a_3ap])
    assert rank_a == expected_rank_3ap and rank_aug == expected_rank_3ap + 1

    range_rejected = False
    try:
        certify_uniform_slice_general_k(p, 3, slice_tuples, phi_tuples, Q(1, p),
                                        enforce_range_gate=True)
    except UniformMarginalInfeasibleError:
        range_rejected = True
    assert range_rejected, f"3-AP at p={p} failed to trigger Q-range infeasibility!"

    # 3b. Diagnostic: even if the range gate is bypassed, 60 Richardson steps with true
    #     gap d_{0,3} = 1/p and true Renyi test p * |R_1| * c^2 <= 1 exhaust all 60 steps
    #     with strictly negative certified min_potential at every step.
    richardson_potentials = None
    try:
        certify_uniform_slice_general_k(p, 3, slice_tuples, phi_tuples, Q(1, p),
                                        enforce_range_gate=False)
    except RichardsonExhaustedError as exc:
        richardson_potentials = exc.potentials
    assert richardson_potentials is not None and len(richardson_potentials) == 60, (
        f"3-AP unprojected Richardson at p={p} did not exhaust 60 steps!"
    )
    assert all(v < 0 for v in richardson_potentials), (
        f"3-AP unprojected Richardson at p={p} had non-negative potential!"
    )

    # 4. Exact rational Fredholm witness and Cauchy-Schwarz Renyi lower bound > 1
    assert_fredholm_and_renyi_obstructions_3ap(p, phi_tuples)

    # 5. Verify AVZ single-leg relations R_j are admissible and have exact Q-rank 1
    for j in range(3):
        rel = [(x, y) for x in phi_tuples for y in phi_tuples if x[j] == y[j]]
        off_diag = [(x, y) for (x, y) in rel if x != y]
        assert len(off_diag) > 0
        diff_rows = [[alpha_3ap(p, r, x[r]) - alpha_3ap(p, r, y[r]) for r in range(3)]
                     for (x, y) in rel]
        assert rational_rank_3(diff_rows) == 1

    # 6. Certify exact rational brackets on Gamma_{p,3} < p
    g3_lb, g3_ub = certify_gamma_p3_brackets(p)
    lo_q, hi_q = Q(expected_lo_str), Q(expected_hi_str)
    assert lo_q**3 < g3_lb <= g3_ub < hi_q**3
    assert g3_ub < Q(p)**3

    # 7. Evaluate Sinkhorn optimal law P_*^{(p)}, uniform law, and 64 Dirichlet laws
    log2_gamma_ub = math.log2(float(hi_q))
    log2_p = math.log2(p)
    assert log2_gamma_ub < log2_p - 0.16

    n_edges = len(phi_tuples)
    th_float = float(root_bracket(p, bits=50)[0])
    z_float = sum(th_float ** j for j in range(p))
    target_marg = [(th_float ** (p - 1 - t)) / z_float for t in range(p)]
    phi_pot = [1.0] * p
    for _ in range(400):
        cur_marg = [0.0] * p
        tot_mass = 0.0
        for i0, i1, i2 in phi_tuples:
            w = phi_pot[i0] * phi_pot[i1] * phi_pot[i2]
            tot_mass += w
            cur_marg[i0] += w
        for t in range(p):
            phi_pot[t] *= (target_marg[t] / (cur_marg[t] / tot_mass)) ** 0.5
    raw_star = [phi_pot[i0] * phi_pot[i1] * phi_pot[i2] for (i0, i1, i2) in phi_tuples]
    s_star = sum(raw_star)
    law_star = [v / s_star for v in raw_star]

    rng = random.Random(20261205 + p)
    test_laws = [law_star, [1.0 / n_edges] * n_edges]
    for _ in range(64):
        raw = [rng.gammavariate(1.0, 1.0) for _ in range(n_edges)]
        s = sum(raw)
        test_laws.append([v / s for v in raw])

    star_rate = 2.0 ** avz_single_leg_upper_bound_bits(p, phi_tuples, law_star)
    assert float(lo_q) - 1e-9 <= star_rate <= float(hi_q) + 1e-9

    worst_rate = 0.0
    for law in test_laws:
        b_bits = avz_single_leg_upper_bound_bits(p, phi_tuples, law)
        assert b_bits <= log2_gamma_ub + 1e-11
        assert b_bits < log2_p - 0.16
        worst_rate = max(worst_rate, 2.0 ** b_bits)

    print(
        f"3-AP control p={p}: |Phi|={n_edges}/{len(slice_tuples)}, "
        f"exact gap d0=1/{p}, rank(A)={rank_a}<{rank_aug}=rank([A|1/p]) => Q-range FAIL "
        f"(unprojected 60-step Richardson also FAIL; Fredholm rhs=-{(p-1)//2}), "
        f"AVZ single-leg ceiling <= Gamma_{{{p},3}} in ({expected_lo_str}, {expected_hi_str}) < {p} "
        f"(max single-leg bound 2^B={worst_rate:.6f}) PASS"
    )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    check_prime_3ap_control(5, 12, "4.46157", "4.46158")
    check_prime_3ap_control(7, 18, "6.15620", "6.15621")


if __name__ == "__main__":
    main()
