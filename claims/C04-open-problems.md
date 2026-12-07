# C04 — Open Quantitative & Structural Questions

- **Status:** `C04a` proved (unconditional `lean-compiled` at $p=5$ including `AVZTheorem3General`; `verifier-audited` + `model-audited` for all $p \ge 5$ and general 4-forms $p \ge 42{,}500$; external human specialist review pending). `C04b` uniform `< 2` upper bounds proved (`37/19` on paper; `41/21` at $p=11$, `47/24 < 51/26` for all $p \ge 5$, and `25/13` over all abelian groups `lean-compiled`); dimension-growth lower-bound question open.

---

## 1. Explicit Cutoff $p_0$ for 4-AP Asymptotic Subrank in Characteristic $p$ (`C04a`)

Over every field $K$ of characteristic $p$, the unit-coefficient AP tensor satisfies $\widetilde Q_K(T_{4\text{-AP}})=p$ for **every prime $p\ge5$**. Consequently $\mathrm{prank}_K(T_{4\text{-AP}}^{\otimes m})=p^{m-o(m)}$. [Manuscript, Theorem 1](../manuscripts/asymptotic-subrank-of-four-linear-forms.md)

On the orthogonal complement of the affine kernel of the full-slice Gram matrix $G=p^{-2}AA^{\mathsf T}$, §3 proves, for each odd prime,
$$
 \langle f,Gf\rangle_p\ge\frac{p+1}{2p}\|f\|_2^2,\qquad
 \|(G|_{K_p^\perp})^{-1}\|_{\infty\to\infty}\le\frac{10p}{p+1}.
$$

| Range | Forms | Evidence |
| --- | --- | --- |
| Prime $5\le p\le2003$ | Four AP forms | All 302 finite certificates passed exact residual, positivity and collision tests. [Finite checker](../verifiers/subrank/finite.py) |
| Prime $p\ge2000$ | Four AP forms | The uniform swap-entropy surplus exceeds $0.05257270$ nats before deletions. Their net cost is at most $0.040472$ nats. [Proof and verifiers](../manuscripts/progression-swap-entropy.md) |
| Prime $p\ge42{,}500$ | Four arbitrary pairwise independent forms | A uniform bound on the collision energy and a six-coordinate entropy estimate give full subrank. [Proof and verifier](../manuscripts/uniform-subrank-cutoff.md) |
| Prime $p\ge5{,}000{,}000$ | Four arbitrary pairwise independent forms | Baseline discrete spectral gap, missing-coefficient bound, and rational tail enclosure. [Tail checker](../verifiers/subrank/tail.py) |

**Verification.** All 302 finite certificates ($5 \le p \le 2003$) and the exact rational enclosures for the analytic proofs (`tail.py`, `moderate.py`, `swap.py`, `mixture.py`, `ap_swap_excess.py`) were executed and independently rerun (`Astra`, `Carbon`), alongside brute-force Vandermonde moment/symmetry checks and perturbation-rejection tests. Line-by-line proof checks of the recurrence, Laurent-series gap nonvanishing, discrete inverse, block repairs, and positive-characteristic CVZ/AVZ degree lift passed cross-model review; external human specialist review remains pending.

---

## 2. Dimension Dependence of $\sigma(11, n)$ (`C04b`)

From [`C02`](C02-prime-sd-dichotomy.md), at the smallest non-harmonic prime $p = 11$:
- Known scalar bounds (`Astra`, Section 4 of blind review):
  $$1.8404642577\dots \;\le\; \sigma_{\mathrm{eq}}(11, 1) \;\le\; \sigma(11, 1) \;<\; 2.$$
- Zero-padding makes $n \mapsto \sigma(11, n)$ nondecreasing. For every $n$, $\sigma(11,n)\le 37/19=1.947368\ldots$ by an on-paper counting argument; in [`lean/FourAP/SlopeMinusThree.lean`](../lean/FourAP/SlopeMinusThree.lean), conditional-copy dilate and two-step harmonic bounds prove $\sigma(11,n)\le 41/21$ on $\mathbb{F}_{11}^n$ and $\sigma(p,n)\le 47/24 < 51/26$ across all primes $p\ge5$ (`0 sorry`). [Proofs of the uniform bounds](C04b-slope-minus-three.md)
- **Carry-free transfer obstruction (`Astra`):** The 23-point rational configuration $\{(i, 0) : 0 \le i \le 11\} \cup \{(i, 1) : 0 \le i < 11\}$ in $(U, V)$-coordinates forces $u_{i+1} + v_0 = u_i + v_1$ ($0 \le i < 11$), summing in $\mathbb{F}_{11}^n$ to $11(v_1 - v_0) = 0 \implies u_{11} = u_0$, which collapses distinct rational targets at $(11, 0)$ and $(0, 0)$ in **every** dimension $n$. More generally, a finite rational support lifts preserving source coincidences and target distinctions into *some* $\mathbb{F}_{11}^n$ iff no target-difference vector belongs to the $\mathbb{F}_{11}$-row span of the source-coincidence matrix $M$.

**Open questions:**
1. Does $\sup_{n \ge 1} \sigma(11, n)$ strictly exceed $\sigma(11, 1)$ (for instance, do the 19-point hexagonal-ball witnesses in $\mathbb{Z}^2$, whose target span $[-8, 8]$ wraps mod $11$ at $n = 1$, lift into some $\mathbb{F}_{11}^n$ via $\ker M$ to yield $> 1.8616$)?
2. How does $\lim_{n \to \infty} \sigma(11, n)$ compare with the rational sum–difference exponent $\mathrm{SD}_{\mathbb{Q}}(\{0, 1, \infty\}; -3)$?
