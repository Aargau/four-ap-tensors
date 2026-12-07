# C03 — Fourth-Completion Entropy Slack $\Delta_p > 0.023$ Bits for Every Prime $p \ge 5$

- **Status:** `proved (AI-checked only)` — `model-audited` (`Astra`, `Carbon`, `Mythos`) + `verifier-audited` ([`verifiers/fourth_completion/verify_all.py`](../verifiers/fourth_completion/verify_all.py), rerun on Windows Python 3.14 & Linux Python 3.13, plus independent `mpmath.iv` 40-digit binary interval cross-check); `0 human checks`; `0 Lean kernel checks`.
- **Origin (2026-12-04):** Question prompted by Claude Mythos's observation that numerical fourth-completion entropy slack approaches $\log_2(p / \Gamma_{p,3})$ across primes; blind review question formulated by Gemini Carbon; exact $(p+1)/2$ fibre count, finite signed-orbit repair (`5 ≤ p ≤ 251`), and Multinomial-simplex continuous coupling (`p ≥ 251`) proved and coded by ChatGPT 6.2 Astra; audited and hardened (`[0, 1]` boundary clamp + pure-`Fraction` finite logarithm bounds) by Mythos and Carbon.

---

## Theorem (Fourth-Completion Entropy Inequality)

For each prime $p \ge 5$, let $S_p := \{(a, b, c) \in \{0, \dots, p-1\}^3 : a + b + c = p - 1\}$, let $Z_p(t) := \sum_{j=0}^{p-1} t^j$, and let $\theta_p \in (0, 1)$ be the unique positive root of $\sum_{j=0}^{p-1}\bigl(j - \frac{p-1}{3}\bigr)t^j = 0$. Let $v^{(p)}_j := \theta_p^j / Z_p(\theta_p)$, so
$$2^{H_2(v^{(p)})} = \Gamma_{p, 3} := \min_{0 < t \le 1} Z_p(t)\, t^{-(p-1)/3}.$$
Let $P_*^{(p)}$ be the unique distribution on $S_p$ maximizing $H_2(P)$ subject to all three single-coordinate marginals equaling $v^{(p)}$, and let $\eta_*^{(p)}$ be the pushforward of $P_*^{(p)}$ on $\mathbb{Z}/p\mathbb{Z}$ under $D(a, b, c) := (3(c + 1) - a)/2 \bmod p$ (bijective with $T(a, b, c) := 3c - a \bmod p$).

Then for **every prime $p \ge 5$**,
$$\Delta_p := H_2(\eta_*^{(p)}) - H_2(v^{(p)}) \;>\; 0.023\text{ bits}$$
(with $\Delta_p > 0.10185$ bits certified for all 52 primes $5 \le p \le 251$).

*(Asymptotic benchmark: $\lim_{p \to \infty} \Gamma_{p,3}/p = c_3 = e^{\lambda/3}(1 - e^{-\lambda})/\lambda = 0.841434372343\dots$ where $1/\lambda - 1/(e^\lambda - 1) = 1/3$, $\lambda = 2.149125799907\dots$, giving uniform ceiling $\lim_{p \to \infty} \log_2(p / \Gamma_{p,3}) = \log_2(1/c_3) = 0.249077341915\dots$ bits.)*

---

## Proof Architecture

1. **Exact Fibre Count (all primes $p \ge 5$):** For fixed $t \in \mathbb{Z}/p\mathbb{Z}$, as $c$ runs over $\{0, \dots, p-1\}$, $a(c) = (3c - t) \bmod p$ and $b(c) = (t - 1 - 4c) \bmod p$ each permute $\{0, \dots, p-1\}$ (since $3, -4 \in \mathbb{F}_p^\times$). Thus $\sum_{c=0}^{p-1}(a(c) + b(c) + c) = \frac{3p(p-1)}{2}$, while each integer sum lies in $[0, 3p - 3]$ and is congruent to $-1 \pmod p$, hence equals either $p - 1$ or $2p - 1$. Solving $N_1(p-1) + (p - N_1)(2p - 1) = \frac{3p(p-1)}{2}$ yields $N_1 = \frac{p+1}{2}$ triples in $S_p$ on **every** fibre $T = t$.

2. **Chain-Rule / KL Variational Certificate:** Since $|T^{-1}(t) \cap S_p| = K := \frac{p+1}{2}$ for all $t$ and $|S_p| = \frac{p(p+1)}{2} = p K$, for **any** feasible coupling $R$ on $S_p$ with all three marginals equal to $v^{(p)}$,
   $$\Delta_p \;\ge\; H_2(P_*^{(p)}) - \log_2 K - H_2(v^{(p)}) \;\ge\; H_2(R) - \log_2 K - H_2(v^{(p)}) \;=\; \frac{\ln(p / \Gamma_{p,3}) - D_{\mathrm{KL}}(R \,\|\, \mathrm{Unif}(S_p))}{\ln 2}.$$

3. **Finite Range ($5 \le p \le 251$, [`verify_finite.py`](../verifiers/fourth_completion/verify_finite.py)):** Iterative scaling proposes an integer potential $w$; exact rational arithmetic repairs the marginal discrepancy $v^{(p)} - m$ via explicit signed permutation-orbit differences $B_i$ ($2 \le i \le p-1$) satisfying $3\,\mathrm{marg}(B_i) = E_i - E_1$ and $|B_i| \le 1$ pointwise. Pure-`Fraction` `atanh` logarithm enclosures certify $\Delta_p > 0.10185$ bits (`>= 0.10185218` bits at $p = 251$) at all 52 primes (without relying on `Decimal.ln`).

4. **Infinite Tail ($p \ge 251$, $h = 1/(p+1) \in [0, 1/252]$, [`continuum_parameters.py`](../verifiers/fourth_completion/continuum_parameters.py), [`continuum_coefficients.py`](../verifiers/fourth_completion/continuum_coefficients.py), [`continuum_entropy.py`](../verifiers/fourth_completion/continuum_entropy.py)):**
   - The 1D density $f(x) = f(1)\bigl(1 - (1-\theta_p)(1-x)\bigr)^{-(p+1)}$ on $[0, 1]$ pushes forward under $\mathrm{Binomial}(p-1, x)$ to $v^{(p)}$ identically (via $t = x/(\theta_p + (1-\theta_p)x)$).
   - Pushing the symmetric 2-simplex density $q(x, y, z) = f(1)\bigl(6\sum_{\mathrm{cyc}}\frac{yz}{(1-x)^3} + \sum_{\mathrm{cyc}} G(1-x)\bigr)$ through $\mathrm{Multinomial}(p-1; x, y, z)$ gives an exact feasible coupling $R$ on $S_p$ while sending uniform density $2$ to $\mathrm{Unif}(S_p)$, so $D_{\mathrm{KL}}(R \,\|\, \mathrm{Unif}(S_p)) \le D_{\mathrm{KL}}(q \,\|\, 2)$.
   - Solving $(\mathcal{L}G)(u) = m(u) - 1 - 6u^2$ via centered Taylor series at $u = 1/2$ (with $j = 1$ compatibility guaranteed analytically by orthogonality against $u - 2/3$), rational interval subdivision over 64 $h$-subintervals encloses $G(u) > 0.09812$ on $[0, 1]$ and outward-rounded interval integration on a $96 \times 96$ straightened $(r, s)$-grid proves $D_{\mathrm{KL}}(q \,\|\, 2) < 0.149724$ nats against $\ln(p/\Gamma_{p,3}) > 0.166$ nats, giving $\Delta_p > (0.166 - 0.149724)/0.7 > 0.023$ bits for all $p \ge 251$.

---

## Scope & Companion Dependency for Induced Matchings

Combining `C03` with **Theorem 1** of [`manuscripts/four-colored-progression-matchings.md`](../manuscripts/four-colored-progression-matchings.md) (progression-free hashing + all-primes rational product-law approximation, audited line-by-line across `Carbon`, `Mythos`, and `Astra`, with self-contained companion proof note [`manuscripts/fourth-completion-all-primes.md`](../manuscripts/fourth-completion-all-primes.md); `0` human checks) yields, for **every prime $p \ge 5$**:
$$L_p := \lim_{n \to \infty} M_p(n)^{1/n} \;\ge\; \Gamma_{p, 3}.$$
- This is a **lower bound** on the unrestricted 4-colored progression matching rate $L_p$ (whose exact value in $[\Gamma_{p,3}, p]$ remains open; [`verify_all.py`](../verifiers/fourth_completion/verify_all.py) also certifies $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ for every prime $p \ge 5$, asymptotically $0.841434\,p$ vs. $0.815202\,p$).
- Equality ($=\Gamma_{p, 3}$) holds **within the restricted subclass** of matchings whose first three columns (or, by reversal, last three columns; and at $p = 5$, any three columns) contain no mixed 3-AP triples.
