# C02 — Harmonic vs. Non-Harmonic Prime Sum–Difference Dichotomy for General 4-AP Laws on $\mathbb{F}_p^n$

- **Status:** `lean-compiled` ([`lean/FourAP/PrimeSumDiffDichotomy.lean`](../lean/FourAP/PrimeSumDiffDichotomy.lean), [`lean/Verify.lean`](../lean/Verify.lean); Lean `v4.36.0` / Mathlib `fc4f59e5`, `0 sorry`, axioms `[propext, Classical.choice, Quot.sound]`) + `model-audited` (`Carbon`, `Mythos`, `Astra`) + `verifier-audited` ([`verifiers/verify_claims_1_2.py`](../verifiers/verify_claims_1_2.py)); `0 human checks` (Lean theorem statements pending human / independent cross-model spec audit).
- **Origin (2026-12-04):** Nonlinear violation of `C01` first predicted with a 6-row triangle witness by Claude Mythos, who also identified the equal-marginal benchmark as the problem with three input slopes $\{0, 1, \infty\}$ and output slope $-3$, $\mathrm{SD}(\{0, 1, \infty\}; -3)$ (`arXiv:2511.15135`); harmonic vs. non-harmonic prime split (`{5, 7}` vs. $p \ge 11$), self-contained $(\mathbb{Z}, +, -)$ `11/6` proof, and 7-row hexagonal witness derived by Gemini Carbon; blind line-by-line verification and `q = 3/28` optimization by ChatGPT 6.2 Astra; Lau–Nair `Corollary 3 / Theorem 5` vs. `Theorem 4` citation correction caught by Mythos and verified in primary `.tex` by Carbon.

---

## Theorem

For a prime $p \ge 5$ and $n \ge 1$, let $(X, D)$ range over finitely supported random pairs in $\mathbb{F}_p^n \times \mathbb{F}_p^n$ with $\max\bigl(H(X), H(X+D), H(X+2D)\bigr) > 0$. Define
$$\sigma(p, n) := \sup_{(X, D)} \frac{H(X + 3D)}{\max\bigl(H(X),\, H(X+D),\, H(X+2D)\bigr)},$$
and let $\sigma_{\mathrm{eq}}(p, n) \le \sigma(p, n)$ restrict the supremum to laws satisfying exact equal source entropies $H(X) = H(X+D) = H(X+2D) > 0$.

1. **Harmonic primes ($p \in \{5, 7\}$):** For every $n \ge 1$,
   $$\sigma_{\mathrm{eq}}(p, n) \;\le\; \sigma(p, n) \;\le\; \frac{11}{6} = 1.833333\dots$$
   *(Remark: Via $(U, V) = (X, X + 2D)$, $\sigma(p, n)$ is the sum–difference problem on $\mathbb{F}_p^n$ with three input slopes $\{0, 1, \infty\}$ and output slope $-3$; at $p \in \{5, 7\}$, $\mathrm{PGL}_2(\mathbb{F}_p)$ maps output $-3$ into the harmonic Katz–Tao orbit $\{-1, 2, 1/2\}$. Because $\mathbb{F}_5^n$ and $\mathbb{F}_7^n$ have no $2$-torsion, **Theorem 1** of Atrin Farnamfar, `arXiv:2611.19594v1` (manuscript dated Oct 27, 2026; arXiv v1 Nov 14, 2026) lowers the upper bound to $\frac{209357544569848128}{114631769327023765} = 1.8263483657\dots$, and Theorem 3 Eq. (6)'s five-page standard-direction certificate gives $152/83 \approx 1.831325$; here $11/6$ serves as the elementary `lean-compiled` separating rational inside $[1.826348\dots,\, 1.840464\dots]$.)*

2. **Non-harmonic primes ($p \ge 11$):[^1]** Already at $n = 1$ with exact equal source entropies, for every prime $p \ge 11$,
   $$\sigma(p, n) \;\ge\; \sigma_{\mathrm{eq}}(p, 1) \;\ge\; \frac{15\log 3}{18\log 3 - 5\log 5 - 4\log 2} = 1.8401716729\dots \;>\; \frac{11}{6}$$
   (and $\sigma_{\mathrm{eq}}(p, 1) \ge 1.8404642577\dots$ on the same 7 rows with weights $5/14$ and $3/28$).

[^1]: Projectively, $(0, 1, 2, 3)$ has cross-ratio $\lambda = 4/3$, which is harmonic ($\lambda \in \{-1, 2, 1/2\} \pmod p$) solely at the odd primes $p \in \{5, 7\}$. At $p = 13$, $\lambda^2 - \lambda + 1 = 13/9 \equiv 0 \pmod{13}$, making $p = 13$ the unique **equianharmonic** prime (where the stabilizer of $\{0, 1, 2, 3\}$ in $\mathrm{PGL}_2(\mathbb{F}_{13})$ expands from the Klein four-group $V_4$ to $A_4$ of order $12$, while remaining non-harmonic with $\sigma_{\mathrm{eq}}(13, 1) \ge 1.840464\dots > 11/6$).

---

## Proof Summary & Published Citation

### Part 1 ($p \in \{5, 7\}$, all $n \ge 1$)
Write $(A_0, A_1, A_2, A_3) = (X, X+D, X+2D, X+3D)$ in $G = (\mathbb{F}_p^n, +)$:
- At $p = 5$: set $(U, V) := (3A_1, A_2)$; then $U + V = -A_0$ and $U - V = 2A_3$.
- At $p = 7$: set $(U, V) := (A_0, 5A_1)$; then $U + V = -A_2$ and $U - V = 3A_3$.

Since multiplication by units of $\mathbb{F}_p^\times$ is bijective on $\mathbb{F}_p^n$, Part 1 follows from the general abelian-group inequality
$$6\,H(U - V) \;\le\; 4\,H(U) + 4\,H(V) + 3\,H(U + V)$$
for all finitely supported random variables $U, V$ in **any** abelian group $(\mathbb{G}, +)$:
- **Self-contained proof (`audited` across all 3 models):** Fibre-selector reduction to difference-injective $(U, V)$ ($H(U - V) = H(U, V)$), three conditional-copy extensions creating $z_0 = (a, b), z_1 = (a, c), z_2 = (d, b), z_3 = (d, c), z_4 = (e, a+b-e), z_5 = (e, c)$ with $H(a,b,c,d,e) \ge 6\,H(U,V) - 3\,H(U) - 3\,H(V) - H(U+V)$, and pure $(\mathbb{Z}, +, -)$ reconstruction $(d + b) - (a + b - e) + a - (e + c) = d - c$ recovering $(d, c)$ and hence $(a, b, c, d, e)$ from $(a,\, d+b,\, a+b-e,\, e+c)$, giving $H(a,b,c,d,e) \le H(U) + H(V) + 2\,H(U+V)$.
- **Published reference (`read` in primary `.tex`):** Chin Wa Lau and Chandra Nair, *Information Inequalities via Ideas from Additive Combinatorics*, `arXiv:2312.11017`, **Theorem 5 & Corollary 3** (after Terence Tao and Van Vu, *Deleted Scenes: entropy sumset estimates*, Proposition 3.6), proved directly on an ambient abelian group $(\mathbb{G}, +)$. *(Caution: Do not cite Theorem 4 of `arXiv:2312.11017`, which is stated on a finitely generated torsion-free group $(\mathbb{T}, +)$ via Ruzsa's equivalence theorem and therefore excludes $\mathbb{F}_p^n$.)*

### Part 2 ($p \ge 11$, $n = 1$)
On the 7 integer 4-APs $(0,0,0,0)$ (mass $3/9$) and $(2,1,0,-1)$, $(-2,-1,0,1)$, $(0,1,2,3)$, $(0,-1,-2,-3)$, $(2,0,-2,-4)$, $(-2,0,2,4)$ (mass $1/9$ each):
- For every prime $p \ge 5$, each of $A_0, A_1, A_2 \bmod p$ has mass multiset $(5/9, 2/9, 2/9)$.
- $A_3$ takes values $\{-4, -3, -1, 0, 1, 3, 4\}$ with mass multiset $(3/9, 1/9, 1/9, 1/9, 1/9, 1/9, 1/9)$. Since $\max |A_3| - \min |A_3| \le 8 < 11$ (pairwise differences $\le 8$), all 7 residues stay distinct modulo every prime $p \ge 11$.
- Cross-multiplying $\frac{15\log 3}{18\log 3 - 5\log 5 - 4\log 2} > \frac{11}{6}$ gives $5^{55}\cdot 2^{44} = 50000^{11} > 3^{108}$, verified in exact integer arithmetic (`4.8828 × 10^51 > 3.3814 × 10^51`). *(At $p \in \{5, 7\}$, collisions modulo $p$ reduce $A_3$ to 5 values with ratio `1.53056659...`.)* $\square$
