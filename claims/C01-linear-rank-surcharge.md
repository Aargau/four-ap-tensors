# C01 — Linear-Law Rank-Surcharge Theorem for $k$-Term Progressions

- **Lean coverage.** `lean-compiled` covers the affine necessity and sufficiency theorem for distinct scalars and the canonical all-ones obstruction below. Lean `v4.36.0` / Mathlib `fc4f59e5`, `0 sorry`, axioms `[propext, Classical.choice, Quot.sound]`. [Proofs](../lean/FourAP/LinearRankSurcharge.lean) and [checked theorem statements](../lean/Verify.lean).
- **Review.** `model-audited` (`Carbon`, `Mythos`, `Astra`), `verifier-audited` for the [finite checks](../verifiers/verify_claims_1_2.py), `0 human checks`.
- **Origin (2026-12-04):** Question on the `3 → 4` progression transition posed by Justin Bronder; inequality conjectured and tested via Kronecker pencils by Claude Mythos; Kronecker-free polynomial necessity and fixed $\mathbb{F}^n$ block sufficiency proved by Gemini Carbon (with $R_w(s)$ factorization simplified by Mythos); projective $\mathbb{P}^1(\mathbb{F}_q)$ sharpness verified blindly by ChatGPT 6.2 Astra.

---

## Theorem (Affine Form)

Let $\mathbb{F}$ be a field, let $k \ge 3$ and $n \ge 1$ be integers, and let $\alpha_0, \alpha_1, \dots, \alpha_{k-1} \in \mathbb{F}$ be pairwise distinct scalars (so $|\mathbb{F}| \ge k$). Define $\pi_j : \mathbb{F}^n \times \mathbb{F}^n \to \mathbb{F}^n$ by $\pi_j(x, d) := x + \alpha_j d$ for $0 \le j \le k - 1$.

An integer tuple $(r_0, \dots, r_{k-1}) \in \mathbb{Z}^k$ is realized as $r_j = \dim_{\mathbb{F}} \pi_j(W)$ for some $h$-dimensional $\mathbb{F}$-linear subspace $W \subseteq \mathbb{F}^n \times \mathbb{F}^n$ if and only if:
1. $0 \le r_j \le \min(h, n)$ for every $j \in \{0, \dots, k-1\}$, and
2. for every $m \in \{0, \dots, k-1\}$,
   $$\sum_{j \ne m} r_j \;\ge\; h + (k - 3) r_m.$$

**Projective Variant on $\mathbb{P}^1(\mathbb{F})$:** For $k \ge 3$ pairwise linearly independent scalar forms $\pi_j(x, d) = \lambda_j x + \mu_j d$ on $\mathbb{F}^n \times \mathbb{F}^n$:
- **Necessity (on paper, model-audited).** Conditions (1) and (2) hold whenever the $k$ projective slopes exist, including $k = q + 1$ over $\mathbb{F}_q$.
- **Sufficiency for $|\mathbb{F}| \ge k$ (on paper, model-audited).** For any such choice of projective slopes and any $h,n$, every tuple satisfying (1) and (2) is realized.
- **Obstruction at $k=q+1$, $h=n=1$.** The `lean-compiled` theorem `FourAP.projective_all_ones_impossible_at_card_add_one` says that for every one-dimensional linear subspace $W\subseteq\mathbb{F}_q^2$, one of the canonical forms $x+\alpha d$ ($\alpha\in\mathbb{F}_q$) or $d$ vanishes on $W$. Hence these forms cannot realize $(1,\ldots,1)$.

To complete the obstruction on paper, substitute $(1,\ldots,1)$ into (1) and (2) to see that it is admissible. Any list of $q+1$ distinct projective slopes differs from the canonical list only by reordering and nonzero rescaling of the forms, which preserve the all-ones obstruction. Together with the sufficiency statement above, this gives the criterion $|\mathbb{F}|\ge k$ for realizing every admissible tuple.

---

## Self-Contained Proof

### Necessity
Clearly $0 \le r_j \le \min(h, n)$. By index permutation it suffices to prove (2) for $m = 0$. Apply the linear automorphism $(x, d) \mapsto (u, d) := (x + \alpha_0 d, d)$ so $\pi_0(u, d) = u$ and $\pi_j(u, d) = u + \mu_j d$ ($1 \le j \le k-1$) with $\mu_j := \alpha_j - \alpha_0 \in \mathbb{F}^\times$ pairwise distinct. Put $\beta_j := \mu_j^{-1} \in \mathbb{F}^\times$ (pairwise distinct), $\pi_{\mathrm{aux}}(u, d) := d$, and $K_j := W \cap \ker \pi_j$ ($\dim K_j = d_j := h - r_j$).

Define $\Psi : \bigoplus_{j=1}^{k-1} K_j \to \pi_0(W)$ by $\Psi(w_1, \dots, w_{k-1}) := \sum_{j=1}^{k-1} \pi_0(w_j)$, so $\dim \mathrm{im}\,\Psi \le r_0 = h - d_0$. Set
$$H_w(s) := \sum_{j=1}^{k-1} \left(\prod_{\substack{1 \le i \le k-1 \\ i \ne j}} (s - \beta_i)\right) w_j = \sum_{t=0}^{k-2} z_t(w)\, s^t \in W[s].$$
Since $w_j \in K_j$ gives $\pi_{\mathrm{aux}}(w_j) = -\beta_j \pi_0(w_j)$, summing $\pi_{\mathrm{aux}}(w_j) + s\,\pi_0(w_j) = (s - \beta_j)\pi_0(w_j)$ yields
$$R_w(s) := \pi_{\mathrm{aux}}\bigl(H_w(s)\bigr) + s\,\pi_0\bigl(H_w(s)\bigr) = \left(\prod_{i=1}^{k-1}(s - \beta_i)\right) \Psi(w).$$
Hence $R_w(s) \equiv 0 \iff w \in \ker \Psi$. Filtering $F_{k-1} := \ker \Psi$ by $F_t := \{w \in \ker \Psi : z_{k-2}(w) = \dots = z_t(w) = 0\}$ ($1 \le t \le k-2$) sends each quotient $F_t / F_{t-1} \hookrightarrow K_0$ via $z_{t-1}$ (since $\pi_0(z_{k-2}) = 0$ and $\pi_0(z_{t-1}) = -\pi_{\mathrm{aux}}(z_t) = 0$ on $F_t$). On $F_1$, both $\pi_0(z_0) = 0$ and $\pi_{\mathrm{aux}}(z_0) = 0$, forcing $z_0 = 0$, $H_w(s) \equiv 0$, and $w_r = H_w(\beta_r)/\prod_{i \ne r}(\beta_r - \beta_i) = 0$. Thus $F_1 = \{0\}$ and $\dim \ker \Psi \le (k - 2) d_0$. Rank–nullity gives $\sum_{j=1}^{k-1} d_j \le (h - d_0) + (k - 2) d_0 = h + (k - 3) d_0$, i.e., $\sum_{j=1}^{k-1} r_j \ge h + (k - 3) r_0$.

### Sufficiency
Reorder indices so $r_{k-1} = r_{\max} \le \min(h, n)$ and $d_{k-1} = d_{\min} = h - r_{\max}$. Condition (2) at $m = k - 1$ is $h \ge 2 d_{\min} + \sum_{j=0}^{k-1}(d_j - d_{\min})$. Set $c := d_{\min} \ge 0$, $g_j := d_j - d_{\min} \ge 0$, and $f := h - 2c - \sum_{j=0}^{k-1} g_j \ge 0$. Embed $c$ copies of $\mathbb{F} \times \mathbb{F}$, $g_j$ copies of $\{(-\alpha_j t, t) : t \in \mathbb{F}\}$ ($0 \le j \le k-1$), and $f$ copies of $\{(t, 0) : t \in \mathbb{F}\}$ into $c + \sum_j g_j + f = h - c = r_{\max} \le n$ coordinates of $\mathbb{F}^n \times \mathbb{F}^n$ (zero-padding the remaining $n - r_{\max}$ coordinates). Then $\dim W = h$ and $\dim \pi_i(W) = h - (c + g_i) = r_i$ for all $i$. $\square$
