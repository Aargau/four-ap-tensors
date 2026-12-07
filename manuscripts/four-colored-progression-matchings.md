# Four-colored arithmetic progression matchings over finite fields

**Justin Bronder** · Independent researcher

Working draft v1.2 · December 6, 2026 · [bronder@corabo.com](mailto:bronder@corabo.com)

Justin Bronder directed the investigation. AI models developed the arguments, wrote the verification programs, and reviewed the draft (details in §8). Human specialist review is pending.

[Download the typeset PDF](four-colored-progression-matchings.pdf?raw=true)

## Abstract

Let $M_{p,4}(n)$ be the maximum size of a four-colored four-term arithmetic progression (4-AP) matching in $(\mathbb{Z}/p\mathbb{Z})^n$: a list of ordered 4-APs $(x_{i,0}, x_{i,1}, x_{i,2}, x_{i,3})$ whose columns are injective and admit no cross-row 4-APs. For **every prime $p \ge 5$**, we prove that its exponential growth rate $L_{p,4} = \lim_{n \to \infty} M_{p,4}(n)^{1/n}$ is at least the sharp three-colored 3-AP matching rate $\Gamma_{p,3}$ of Kleinberg, Sawin, and Speyer (Theorem 1). While monotonicity ($r_3 \le r_4$) is immediate for single-color AP-free sets, it fails to transfer as a black box to multicolored matchings because appending the uniquely forced fourth term $x_{i,3} = 2x_{i,2} - x_{i,1}$ to a 3-AP matching can create repeated fourth vertices across rows. We overcome this by opening up the Kleinberg–Sawin–Speyer type-class and Behrend progression-free hashing construction to enforce fourth-column injectivity simultaneously, reducing the rate bound to a fourth-completion entropy inequality that we prove uniformly across all primes $p \ge 5$: $\Delta_p := H(\eta_p) - H(\nu_p) > 0.023\text{ bits}$ at the optimal geometric marginal (Theorem 2).

Our construction produces matchings with a *clean first-three projection* (no cross-row 3-APs in the first three columns), and column reversal gives a companion family with a *clean last-three projection*. Consequently, $\Gamma_{p,3}$ is the **exact** exponential growth rate within each of those two clean-projection subclasses separately (and within every three-column clean-projection subclass at $p = 5$), whereas the unrestricted optimum $L_{p,4} \in [\Gamma_{p,3}, p]$ remains wide open. Independently, we give a finitary black-box quadratic-norm transfer mapping any four-colored sum-free family of size $s$ in $\mathbb{F}_{p^h}$ to a 4-AP matching of size at least $\frac{(q-1)^2(q+1)}{6q^2} s$ in $\mathbb{F}_p^{2h}$ ($q = p^h$), yielding base $\sqrt{p\Gamma_{p,4}} < \Gamma_{p,3}$ at every prime $p \ge 5$ (Theorem 3). Finally, Theorem 1 implies an exponential lower bound of base at least $\Gamma_{p,3}$ on the minimum partition rank over all faithful weightings of the 4-AP indicator tensor over **every** coefficient field $K$ (Corollary 1), contrasting with our companion result that the *unweighted* indicator tensor in characteristic $p$ has full asymptotic subrank and partition-rank base $p$. All finite and interval-arithmetic certificates are reproducible via `python verifiers/fourth_completion/verify_all.py`.

| Headline Result | Scope | Verification Status |
| :--- | :--- | :--- |
| $L_{p,4} \ge \Gamma_{p,3}$ (exact in clean first-three and clean last-three subclasses) and faithful partition-rank base $\ge \Gamma_{p,3}$ | Every prime $p \ge 5$, every coefficient field (Thms 1–2, Prop 1, Cor 1, §6) | `model-audited` proof (hash isolation, clean-projection exactness, partition rank); `verifier-audited` entropy slack $\Delta_p > 0.023\text{ bits}$ ([`verifiers/fourth_completion/`](../verifiers/fourth_completion/); *not in Lean*) |
| Finitary quadratic-norm transfer $M_{p,4}(2h) \ge \frac{(q-1)^2(q+1)}{6q^2} s$ and $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ | Every prime $p \ge 5$, $q = p^h$ (Thm 3) | `model-audited` transfer proof (norm shells and independent-set orientation filter); `verifier-audited` rate comparison $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ ([`verify_all.py`](../verifiers/fourth_completion/verify_all.py); *not in Lean*) |
| Unrestricted 4-colored progression-matching rate $L_{p,4} \in [\Gamma_{p,3}, p]$ | Primes $p \ge 5$ | `open` |

*Note: None of the asymptotic matching theorems in this manuscript are formalized in Lean 4; the single-copy Lean modules (`C01`, `C02`, `C04b`) and the $p = 5$ subrank formalization in [`lean/FourAP/`](../lean/FourAP/) do not machine-check the results above.*

---

## 1. Introduction

### 1.1 Background and motivation

Let $p \ge 5$ be a prime and work in the finite vector space $\mathbb{F}_p^n \cong (\mathbb{Z}/p\mathbb{Z})^n$. For single-color arithmetic-progression-free sets, the maximum size $r_k(\mathbb{F}_p^n)$ of a subset containing no nontrivial $k$-term arithmetic progression ($k$-AP) satisfies the trivial monotonicity $r_3(\mathbb{F}_p^n) \le r_4(\mathbb{F}_p^n)$, since any set avoiding 3-APs automatically avoids 4-APs.

In the multicolored (matching) formulation—introduced in the polynomial-method literature for 3-APs and sum-free triples by Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and Umans [1], and studied for general linear systems as *multicolored $T$-free sets* by Mimura and Tokushige [6]—one instead asks for the maximum number $M_{p,k}(n)$ of ordered $k$-APs $(x_{i,0}, \dots, x_{i,k-1})$ in $\mathbb{F}_p^n$ such that every coordinate column is injective and no $k$-AP can be formed by choosing entries from different rows. For $k = 3$, the exponential growth rate $L_{p,3} := \lim_{n \to \infty} M_{p,3}(n)^{1/n}$ is completely determined: Blasiak et al. [1] proved the slice-rank upper bound $M_{p,3}(n) \le 3\Gamma_{p,3}^n$, while Kleinberg, Sawin, and Speyer [4]—together with the optimal-marginal theorem proved independently by Pebody [10] and Norin [8]—constructed matchings attaining the matching lower rate, establishing $L_{p,3} = \Gamma_{p,3}$.

For $k = 4$, by contrast, even the baseline monotonicity inequality $L_{p,4} \ge L_{p,3} = \Gamma_{p,3}$ is not automatic. The goal of this paper is to prove $L_{p,4} \ge \Gamma_{p,3}$ for every prime $p \ge 5$, to characterize $\Gamma_{p,3}$ as the exact rate within two natural clean-projection subclasses, and to record an independent finitary transfer construction from four-colored sum-free sets.

### 1.2 Why black-box extension fails, and what remains open

Given an arbitrary three-colored 3-AP matching $\{(x_{i,0}, x_{i,1}, x_{i,2})\}_{i=1}^m$ in $\mathbb{F}_p^n$, each row has a uniquely forced fourth arithmetic-progression term

$$
x_{i,3} := 2x_{i,2} - x_{i,1}.
$$

One might hope to extend the 3-AP matching into a 4-AP matching simply by appending $x_{i,3}$ as a fourth column. Any cross-row 4-AP $(x_{i_0,0}, x_{i_1,1}, x_{i_2,2}, x_{i_3,3})$ would restrict on its first three coordinates to a 3-AP, forcing $i_0 = i_1 = i_2$ by the 3-AP matching property, which in turn forces $x_{i_3,3} = x_{i_0,3}$. However, the fourth column $i \mapsto x_{i,3}$ **need not be injective**: distinct rows $i \ne j$ can share the same fourth completion $2x_{i,2} - x_{i,1} = 2x_{j,2} - x_{j,1}$. Deleting colliding rows after the fact can lose an arbitrary fraction of the matching if the fourth completions concentrate on a small set, so a black-box extension from an arbitrary 3-AP matching does not establish $L_{p,4} \ge \Gamma_{p,3}$.

At the same time, it is important to state honestly what $L_{p,4} \ge \Gamma_{p,3}$ does and does not resolve. Proving $L_{p,4} \ge \Gamma_{p,3}$ recovers for multicolored matchings the monotonicity baseline expected by analogy with single-color AP-free sets ($r_3 \le r_4$), and shows that $\Gamma_{p,3}$ is exact whenever one forbids mixed 3-APs in either the first three or the last three columns. It does **not** narrow the wide open gap $L_{p,4} \in [\Gamma_{p,3}, p]$ for unrestricted four-colored 4-AP matchings. In particular, any unrestricted matching beating $\Gamma_{p,3}^n$ must exploit cross-row 3-APs in *both* its first-three and last-three projections whose fourth completions miss the remaining column. On the upper-bound side, our companion manuscript [*Asymptotic subrank of tensors supported on four linear forms*](asymptotic-subrank-of-four-linear-forms.md) explains algebraically why unweighted tensor methods in characteristic $p$ stall at the trivial ceiling $p^n$: the unweighted $0/1$ indicator tensor of 4-APs in $\mathbb{F}_p$ has full asymptotic subrank $p$ over every field of characteristic $p$, forcing its partition rank on $\mathbb{F}_p^n$ to be $p^{n - o(n)}$.

### 1.3 Proof overview and reproducibility

Our main proof goes *inside* the Kleinberg–Sawin–Speyer (KSS) construction rather than treating a 3-AP matching as a black box:

1. **Simultaneous Behrend hashing of all four columns (§3–§4.1).** Re-parameterizing 4-APs in KSS coordinates $(x_0, x_1, x_2, x_3) = (a, -b/2, c + \mathbf{1}, D)$ maps the first-three equation to the integer digit-sum simplex $S_p = \{(a,b,c) \in \{0, \dots, p-1\}^3 : a + b + c = p - 1\}$ with fourth coordinate $D(a,b,c) = (3(c+1) - a)/2 \bmod p$. For any rational maximum-entropy law $P$ on $S_p$ with common marginal $\nu$ and fourth-coordinate pushforward $\eta = D_\# P$, we run a single progression-free Behrend hash over $\mathbb{F}_q$ on candidate triples of joint type $P$ and delete both first-three conflicts (against all triples of marginal type $\nu$) and fourth-coordinate collisions (against candidate triples of joint type $P$). Because all four collision conditions keep the integer difference $\ell - \ell' = (a - c) - (a' - c')$ nonzero modulo $q$, this yields $L_{p,4} \ge 2^{\min\{H(\nu), H(\eta)\}}$ (Proposition 1).
2. **All-primes fourth-completion entropy slack (§3.3, §4.2).** To recover the full rate $\Gamma_{p,3} = 2^{H(\nu_p)}$ at the KSS optimal geometric marginal $\nu_p$, it suffices to prove strict entropy slack $\Delta_p := H(\eta_p) - H(\nu_p) > 0$ at the maximum-entropy coupling $P_p^{\ast}$ on $S_p$, so that rational product-law approximations to $P_p^{\ast}$ preserve $H(\eta^{(k)}) > H(\nu^{(k)})$. We establish the uniform strict bound $\Delta_p > 0.023\text{ bits}$ for **every prime $p \ge 5$** (Theorem 2, detailed in the companion proof note [`fourth-completion-all-primes.md`](fourth-completion-all-primes.md)): every fibre of $D$ on $S_p$ has exact size $(p+1)/2$, reducing $\Delta_p$ to a KL-divergence variational inequality; for $5 \le p \le 251$, exact rational signed-orbit repair certifies $\Delta_p > 0.10185\text{ bits}$; for $p \ge 251$, pushing a strictly positive symmetric 2-simplex density through a $\mathrm{Multinomial}(p-1; x, y, z)$ kernel yields an exact feasible coupling whose KL divergence is bounded via outward-rounded interval arithmetic.
3. **Finitary quadratic-norm transfer (§5).** As an independent, completely black-box alternative, Theorem 3 lifts any four-colored sum-free family of size $s$ in $\mathbb{F}_{p^h}$ via the norm map $N : \mathbb{F}_{p^{2h}} \to \mathbb{F}_{p^h}$ and a degree-2 independent-set orientation filter to a 4-AP matching of size at least $\frac{(q-1)^2(q+1)}{6q^2} s$ in $\mathbb{F}_p^{2h}$ ($q = p^h$). Combined with Lovász–Sauermann [5], this achieves rate $\sqrt{p\Gamma_{p,4}}$, which we certify is strictly smaller than $\Gamma_{p,3}$ at every prime $p \ge 5$.
4. **Faithful partition rank (§6).** Every 4-AP matching restricts any faithfully weighted 4-AP tensor to a diagonal tensor of equal size, so Theorem 1 upgrades the lower bound on Karingula and Lovett's faithful partition-rank question [3] to base $\Gamma_{p,3}$ over every prime $p \ge 5$ and every coefficient field $K$ (Corollary 1).

Every finite rational check, continuum interval enclosure, and rate comparison in this paper is verified by a single standard-library Python script (Section 7):

```console
python verifiers/fourth_completion/verify_all.py
```

---

## 2. Preliminaries and main results

### 2.1 Standard definitions and notation

Fix a prime $p \ge 5$ and identify $\mathbb{F}_p^n = (\mathbb{Z}/p\mathbb{Z})^n$. All Shannon entropies $H(\cdot)$ are measured in bits (base-2 logarithms), while Kullback–Leibler divergences $D_{\mathrm{KL}}(\cdot \Vert \cdot)$ are explicitly marked in bits or nats according to context.

- **$k$-AP-free sets.** For an integer $k \ge 3$, a subset $A \subseteq \mathbb{F}_p^n$ is *$k$-AP-free* if it contains no nontrivial $k$-term arithmetic progression $(x, x + d, \dots, x + (k-1)d)$ with $d \ne 0$. Its maximum cardinality is denoted $r_k(\mathbb{F}_p^n)$. Clearly $r_3(\mathbb{F}_p^n) \le r_4(\mathbb{F}_p^n)$.

- **$k$-colored $k$-AP matchings.** For $k \ge 3$, a *$k$-colored $k$-AP matching* of size $m$ in $\mathbb{F}_p^n$ is an ordered list of $m$ rows

  $$
  (x_{i,0}, x_{i,1}, \dots, x_{i,k-1}) \in (\mathbb{F}_p^n)^k \qquad (1 \le i \le m)
  $$

  satisfying three conditions:
  1. each row is a $k$-term arithmetic progression in $\mathbb{F}_p^n$, i.e., $x_{i,j} - 2x_{i,j+1} + x_{i,j+2} = 0$ for $0 \le j \le k-3$ (constant progressions $x_{i,0} = \dots = x_{i,k-1}$ are permitted);
  2. each column $i \mapsto x_{i,j}$ ($0 \le j \le k-1$) is injective;
  3. whenever $(x_{i_0,0}, x_{i_1,1}, \dots, x_{i_{k-1},k-1})$ is a $k$-term arithmetic progression in $\mathbb{F}_p^n$, one has $i_0 = i_1 = \dots = i_{k-1}$.

  In the terminology of Mimura and Tokushige [6, Definition 4.2], a four-colored 4-AP matching is a *multicolored $T$-free set* for the two-equation linear system $x_0 - 2x_1 + x_2 = x_1 - 2x_2 + x_3 = 0$. Equivalently, it is an induced matching in the $k$-partite $k$-uniform hypergraph whose edges are the $k$-APs in $\mathbb{F}_p^n$.

- **Maximum size and asymptotic growth rate.** Write $M_{p,k}(n)$ for the maximum size $m$ of a $k$-colored $k$-AP matching in $\mathbb{F}_p^n$. For brevity when $k = 4$, we occasionally note $M_p(n) := M_{p,4}(n)$ to align with earlier drafts. Taking coordinatewise Cartesian products of matchings in $\mathbb{F}_p^{n_1}$ and $\mathbb{F}_p^{n_2}$ shows supermultiplicativity $M_{p,k}(n_1 + n_2) \ge M_{p,k}(n_1) M_{p,k}(n_2)$. Together with the trivial bounds $1 \le M_{p,k}(n) \le p^n$, Fekete's lemma yields the well-defined exponential growth rate

  $$
  L_{p,k} := \lim_{n \to \infty} M_{p,k}(n)^{1/n} = \sup_{n \ge 1} M_{p,k}(n)^{1/n} \in [1, p].
  $$

- **Clean three-column projections.** Given a four-colored 4-AP matching $\{(x_{i,0}, x_{i,1}, x_{i,2}, x_{i,3})\}_{i=1}^m$ and a three-element index set $I = \{a < b < c\} \subset \{0, 1, 2, 3\}$, we say the matching has a *clean $I$-projection* if no cross-row tuple $(x_{i_a, a}, x_{i_b, b}, x_{i_c, c})$ satisfies the induced three-term progression relation $(c - b)x_{i_a, a} - (c - a)x_{i_b, b} + (b - a)x_{i_c, c} = 0$ unless $i_a = i_b = i_c$. In particular, a *clean first-three projection* ($I = \{0, 1, 2\}$) means the first three columns form a three-colored 3-AP matching; a *clean last-three projection* ($I = \{1, 2, 3\}$) means the last three columns form a three-colored 3-AP matching.

- **The Kleinberg–Sawin–Speyer constants** ($\Gamma_{p,k}$). For every prime $p \ge 5$ and integer $k \ge 3$, define

  $$
  \Gamma_{p,k} := \min_{0 < t \le 1} \bigl(1 + t + \dots + t^{p-1}\bigr)\, t^{-(p-1)/k}.
  $$

  By Blasiak et al. [1], Kleinberg–Sawin–Speyer [4], Pebody [10], and Norin [8], the three-colored 3-AP matching rate is sharp:

  $$
  M_{p,3}(n) \le 3\Gamma_{p,3}^n \qquad \text{and} \qquad L_{p,3} = \Gamma_{p,3}.
  $$

  For $k = 4$, Lovász and Sauermann [5, Theorem 1.3] proved that $\mathbb{F}_p^h$ admits a four-colored *sum-free* family (i.e., rows $(y_{i,0}, y_{i,1}, y_{i,2}, y_{i,3})$ where $\sum_{j=0}^3 y_{i_j, j} = 0$ holds if and only if $i_0 = i_1 = i_2 = i_3$) of size at least $\Gamma_{p,4}^{h - O_p(\sqrt{h})}$. As $p \to \infty$, the normalized three-color constant decreases monotonically to

  $$
  \frac{\Gamma_{p,3}}{p} \downarrow c_3 := \frac{e^{\lambda/3}(1 - e^{-\lambda})}{\lambda} = 0.8414343723\ldots,
  $$

  where $\lambda = 2.1491257999\ldots$ is the unique positive root of $1/\lambda - 1/(e^{\lambda} - 1) = 1/3$ (giving the asymptotic ceiling $\lim_{p \to \infty} \log_2(p / \Gamma_{p,3}) = \log_2(1/c_3) = 0.2490773419\ldots\text{ bits}$).

### 2.2 Main theorem

We can now state our main result entirely in standard community notation.

**Theorem 1 (Four-colored 4-AP matching rate and clean-projection exactness).** For **every prime $p \ge 5$**, the asymptotic growth rate of four-colored four-term arithmetic progression matchings in $(\mathbb{Z}/p\mathbb{Z})^n$ satisfies

$$
L_{p,4} = \lim_{n \to \infty} M_{p,4}(n)^{1/n} \ge \Gamma_{p,3}.
$$

Moreover:
1. There exist four-colored 4-AP matchings attaining exponential growth rate $\Gamma_{p,3}$ with a **clean first-three projection**, and—by reversing column order—companion matchings attaining rate $\Gamma_{p,3}$ with a **clean last-three projection**.
2. Conversely, every four-colored 4-AP matching in $(\mathbb{Z}/p\mathbb{Z})^n$ with a clean three-column projection has size at most $\Gamma_{p,3}^n$. Thus $\Gamma_{p,3}$ is the **exact** exponential growth rate within the clean-first-three subclass and within the clean-last-three subclass separately (and, at $p = 5$, within every specified three-column clean-projection subclass).

The proof of Theorem 1 combines two ingredients developed in Sections 3 and 4: a general type-class Behrend hashing criterion for fourth completions (**Proposition 1**) and a uniform strict fourth-completion entropy inequality across all primes $p \ge 5$ (**Theorem 2**). Section 5 presents our independent black-box quadratic-norm transfer (**Theorem 3**), and Section 6 deduces the faithful partition-rank lower bound (**Corollary 1**) and discusses the open range $L_{p,4} \in [\Gamma_{p,3}, p]$.

---

## 3. The KSS progression parameterization and fourth-completion entropy

To go inside the Kleinberg–Sawin–Speyer construction and control fourth-coordinate collisions, we first re-parameterize 4-APs in $\mathbb{F}_p^n$ in terms of integer digit triples summing to $p - 1$.

### 3.1 Re-parameterizing 4-APs on the digit-sum simplex $S_p$

Let $(x_0, x_1, x_2, x_3) \in \mathbb{F}_p^4$ be a four-term arithmetic progression, so that $x_0 - 2x_1 + x_2 = 0$ and $x_1 - 2x_2 + x_3 = 0$ in $\mathbb{F}_p$. Since $p \ge 5$ is odd, $2$ is invertible modulo $p$, and we may change variables on the first three coordinates by setting

$$
(x_0, x_1, x_2) = (a,\; -b/2,\; c + 1) \qquad \text{in } \mathbb{F}_p,
$$

where $a, b, c$ are represented by integer digits in $\{0, 1, \dots, p - 1\}$. Substituting into the first-three progression equation gives

$$
x_0 - 2x_1 + x_2 = a - 2(-b/2) + (c + 1) = a + b + c + 1 \equiv 0 \pmod{p},
$$

which is equivalent to the congruence $a + b + c \equiv p - 1 \pmod{p}$.

The affine shift $+1$ in $x_2 = c + 1$ is the key rigidity device of Kleinberg–Sawin–Speyer [4]. Viewed as integers in $\{0, \dots, p - 1\}$, any triple $(a, b, c)$ satisfying $a + b + c \equiv p - 1 \pmod{p}$ must have integer sum equal to either $p - 1$ or $2p - 1$, and in particular **at least $p - 1$**. Consequently, for three words $a, b, c \in \{0, \dots, p - 1\}^n$ whose empirical digit means all equal $(p - 1)/3$, the total integer sum across all $n$ coordinates is exactly $n(p - 1)$. No coordinate can therefore wrap around to $2p - 1$: the modular congruence $a + b + c \equiv (p - 1)\mathbf{1} \pmod{p}$ forces the **integer equality** $a_r + b_r + c_r = p - 1$ in every coordinate $r \in \{1, \dots, n\}$.

This reduces the first-three progression constraint coordinatewise to the discrete *digit-sum simplex*

$$
S_p := \bigl\{(a, b, c) \in \{0, 1, \dots, p - 1\}^3 : a + b + c = p - 1\bigr\}.
$$

Given $(a, b, c) \in S_p$, the fourth term $x_3 = 2x_2 - x_1$ of the progression is uniquely determined in $\mathbb{F}_p$ by substituting $b \equiv p - 1 - a - c \equiv -1 - a - c \pmod{p}$:

$$
x_3 = 2(c + 1) - (-b/2) = 2(c + 1) + \frac{b}{2} \equiv 2(c + 1) + \frac{-1 - a - c}{2} \equiv \frac{3(c + 1) - a}{2} \pmod{p}.
$$

We therefore define the *fourth-completion map* $D : S_p \to \mathbb{F}_p$ by

$$
D(a, b, c) := \frac{3(c + 1) - a}{2} \bmod p.
$$

In coordinatewise vector form on $\mathbb{F}_p^n$, every triple $(a, b, c) \in S_p^n$ encodes the four-term arithmetic progression

$$
(x_0, x_1, x_2, x_3) = (a,\; -b/2,\; c + \mathbf{1},\; D(a, b, c)) \in (\mathbb{F}_p^n)^4.
$$

### 3.2 The fourth-completion hashing criterion

For any probability distribution $P$ on $S_p$, let $\eta = D_\# P$ denote its pushforward distribution on $\mathbb{F}_p$ under $D$, so that $\eta(d) = \sum_{(a,b,c) \in S_p : D(a,b,c) = d} P(a,b,c)$. Our first technical result gives a sufficient entropy condition under which the KSS type-class and Behrend hashing construction isolates all four columns simultaneously.

**Proposition 1 (Fourth-completion hashing criterion).** Let $P$ be a rational probability distribution on $S_p$ whose three single-coordinate marginals all equal $\nu$, and suppose that $P$ maximizes joint Shannon entropy $H(Q)$ among all probability distributions $Q$ on $S_p$ having those same three marginals. Let $\eta = D_\# P$ be the pushforward of $P$ under $D(a, b, c) = (3(c + 1) - a)/2 \bmod p$. Then

$$
L_{p,4} \ge 2^{\min\{H(\nu),\, H(\eta)\}},
$$

and the witnessing matchings have a clean first-three projection. In particular, whenever $H(\eta) \ge H(\nu)$, the construction preserves the full first-three exponential rate $2^{H(\nu)}$.

*Remark (positive rational product laws).* One convenient family of distributions automatically satisfying the maximum-entropy hypothesis of Proposition 1 is the class of positive rational product laws $P(a, b, c) = \phi_a \phi_b \phi_c / Z$ on $S_p$ (with $\phi_0, \dots, \phi_{p-1} \in \mathbb{Q}_{>0}$ and normalizing constant $Z = \sum_{(a,b,c) \in S_p} \phi_a \phi_b \phi_c$). For any competing distribution $Q$ on $S_p$ with the same three single-coordinate marginals, the expectation $\mathbb{E}_Q[\log_2 P]$ depends only on those marginals, whence

$$
H(Q) = H(P) - D_{\mathrm{KL}}(Q \Vert P)
$$

(with $D_{\mathrm{KL}}$ in bits). Thus $P$ uniquely maximizes joint entropy among *all* distributions on $S_p$ with those marginals, including nonsymmetric competitors.

### 3.3 The all-primes fourth-completion entropy inequality

To apply Proposition 1 near the sharp three-color rate $\Gamma_{p,3}$, we recall the optimal geometric marginal on $\{0, \dots, p - 1\}$. Put $Z_p(t) := \sum_{j=0}^{p-1} t^j$. On $(0, 1]$, the logarithmic derivative $t Z_p'(t) / Z_p(t)$ is the mean of the tilted digit distribution proportional to $t^j$; its derivative with respect to $\log t$ is the variance of that nondegenerate distribution, which is strictly positive. Hence $t Z_p'(t) / Z_p(t)$ increases strictly from $0$ to $(p - 1)/2$ on $(0, 1]$, hitting $(p - 1)/3$ at a unique $\theta_p \in (0, 1)$ solving

$$
\sum_{j=0}^{p-1} \left(j - \frac{p - 1}{3}\right) \theta_p^j = 0.
$$

This $\theta_p$ uniquely minimizes $Z_p(t) t^{-(p-1)/3}$ on $(0, 1]$, and the resulting geometric distribution $\nu_p$ on $\{0, \dots, p - 1\}$ with probabilities

$$
\nu_p(j) := \frac{\theta_p^j}{Z_p(\theta_p)} \qquad (0 \le j \le p - 1)
$$

has mean $(p - 1)/3$ and satisfies $2^{H(\nu_p)} = \Gamma_{p,3}$.

Let $P_p^{\ast}$ be the unique probability distribution on $S_p$ maximizing $H(P)$ subject to all three single-coordinate marginals equaling $\nu_p$, and let $\eta_p := D_\# P_p^{\ast}$ be its fourth-completion pushforward on $\mathbb{F}_p$. (In the companion proof note [`fourth-completion-all-primes.md`](fourth-completion-all-primes.md) and verifier scripts, the triple $(\nu_p, P_p^{\ast}, \eta_p)$ is denoted $(v^{(p)}, P_{\ast}^{(p)}, \eta_{\ast}^{(p)})$.)

**Theorem 2 (All-primes fourth-completion entropy slack; Claim `C03`).** For **every prime $p \ge 5$**, there exists a strictly positive feasible coupling $R > 0$ on $S_p$ whose three single-coordinate marginals all equal $\nu_p$. Consequently $P_p^{\ast}$ exists, is unique, and is strictly positive on every triple of $S_p$, and its fourth-completion pushforward $\eta_p = D_\# P_p^{\ast}$ satisfies the uniform strict entropy slack

$$
\Delta_p := H(\eta_p) - H(\nu_p) > 0.023\text{ bits}
$$

(with $\Delta_p > 0.10185\text{ bits}$ certified in exact rational arithmetic for all $52$ primes $5 \le p \le 251$).

---

## 4. Proofs of Proposition 1, Theorem 2, and Theorem 1

### 4.1 Proof of Proposition 1 (Type-class Behrend hashing with fourth-column isolation)

Let $P$ be a rational law on $S_p$ with common marginal $\nu$ maximizing joint entropy among all distributions on $S_p$ with those three marginals, and set $\eta = D_\# P$. Choose $n$ to be a multiple of a common denominator of all entries of $P$.

**Step 1: Type classes and integer-equality rigidity.** Let $W \subset \{0, \dots, p - 1\}^n$ be the set of words of empirical digit type $\nu$. Define two sets of triples in $W^3$:
- $U := \{(a, b, c) \in W^3 : a + b + c \equiv (p - 1)\mathbf{1} \pmod{p}\}$, the set of *all* 3-AP triples with vertices in $W$;
- $V \subseteq U$, the subset of *candidate* triples whose empirical joint type is $P$.

Because $P$ is supported on $S_p$, its common marginal $\nu$ has mean $(p - 1)/3$. For every $(a, b, c) \in U$, each coordinate sum $a_r + b_r + c_r$ is congruent to $p - 1 \pmod{p}$ and therefore at least $p - 1$ as an integer, while the sum over all $n$ coordinates equals $n(p - 1)$. Hence $a_r + b_r + c_r = p - 1$ holds as an integer equality in every coordinate $r$ on *all* of $U$. As derived in Section 3.1, encoding each triple as $(a, -b/2, c + \mathbf{1}, D(a, b, c)) \in (\mathbb{F}_p^n)^4$ yields a four-term arithmetic progression whose fourth word $D(a, b, c)$ is uniquely determined by $(a, b, c)$.

**Step 2: Cardinalities and conflict-degree bounds.** Write $h := H(P)$, $s := H(\nu)$, and $s_4 := H(\eta)$. By the multinomial formula, any fixed type class on a finite alphabet of constant size has cardinality sandwiched between $2^{n H} / \mathrm{poly}(n)$ and $2^{n H}$. Since $p$ is fixed, only polynomially many joint types on $S_p$ occur at length $n$, and by hypothesis every joint type occurring in $U$ has joint entropy at most $h$. Therefore

$$
|V| \ge \frac{2^{nh}}{\mathrm{poly}(n)}, \qquad |U| \le \mathrm{poly}(n)\, 2^{nh}, \qquad |W| \ge \frac{2^{ns}}{\mathrm{poly}(n)}.
$$

Coordinate permutations act transitively on each type class and commute with the coordinatewise relation defining $U$, $V$, and $D$. Consequently:
- Every vertex in $W$ has the exact same degree $|U|/|W|$ in each of the first three columns of $U$.
- Every candidate $(a, b, c) \in V$ has fourth word $D(a, b, c)$ in the fixed type class $\mathrm{type}(\eta)$ of size $|\mathrm{type}(\eta)| \ge 2^{n s_4} / \mathrm{poly}(n)$, and by permutation transitivity and equivariance its degree in $V$ is exactly $|V| / |\mathrm{type}(\eta)|$.

Put $s_{\ast} := \min(s, s_4)$. For any fixed candidate edge $e \in V$, we count *first-three conflicts* against **all** other edges in $U$ sharing one of its first three vertices (at most $3|U|/|W|$ edges) and *fourth-coordinate conflicts* against all other candidates in $V$ sharing its fourth word (at most $|V|/|\mathrm{type}(\eta)|$ edges). In total, each candidate $e \in V$ has at most

$$
3\frac{|U|}{|W|} + \frac{|V|}{|\mathrm{type}(\eta)|} \le \mathrm{poly}(n)\, 2^{n(h - s_{\ast})}
$$

other edges requiring a collision test.

**Step 3: Behrend progression-free set and affine hash.** Fix $\varepsilon > 0$. By Bertrand's postulate, choose a prime $q > 2(p - 1)$ satisfying

$$
\log_2 q = n(h - s_{\ast} + \varepsilon) + O(1).
$$

Let $B \subset \mathbb{F}_q$ be a 3-AP-free set of size $|B| = q^{1 - o(1)}$ (as $q \to \infty$). Concretely, by Behrend's sphere construction, set $d = \lfloor \sqrt{\log q} \rfloor$ and $K = \lfloor (q/4)^{1/d}/2 \rfloor$, represent integers in base $2K$ using digits in $\{0, \dots, K - 1\}$, and restrict to a single squared-norm level; all represented integers lie below $q/4$, addition of two elements has no carries in base $2K$, and pigeonholing over the $d(K - 1)^2 + 1$ possible squared norms yields a 3-AP-free set of size at least $K^d / (d(K - 1)^2 + 1) = q^{1 - o(1)}$.

Draw independent uniform random $u, v \in \mathbb{F}_q$ and $\alpha \in \mathbb{F}_q^n$. Using integer digit representatives $a, b, c \in \{0, \dots, p - 1\}^n$ (mapped into $\mathbb{F}_q^n$), hash the first three vertex columns by

$$
A(a) = u + \alpha \cdot a, \qquad C(c) = v + \alpha \cdot c, \qquad B'(b) = \frac{u + v + \alpha \cdot ((p - 1)\mathbf{1} - b)}{2} \in \mathbb{F}_q.
$$

Retain a vertex in the first, second, or third column if its hash ($A(a)$, $B'(b)$, or $C(c)$ respectively) lies in $B$. For every triple $(a, b, c) \in U$, the integer identity $a + b + c = (p - 1)\mathbf{1}$ implies $(p - 1)\mathbf{1} - b = a + c$ in $\mathbb{F}_q^n$, so

$$
A(a) + C(c) = 2B'(b) \qquad \text{in } \mathbb{F}_q.
$$

Because $B$ is 3-AP-free in $\mathbb{F}_q$, all three vertices of an edge $(a, b, c) \in U$ survive if and only if $A(a) = C(c) \in B$ (which automatically forces $B'(b) = A(a) \in B$). Since $(A(a), C(c))$ is uniform in $\mathbb{F}_q^2$ as $(u, v)$ varies, each fixed edge of $U$ survives with probability $|B|/q^2$.

**Step 4: Pairwise collision independence across all four coordinates.** Consider two distinct edges $e = (a, b, c) \in V$ and $e' = (a', b', c') \in U$ that share at least one of the four vertices (with $e' \in V$ if they share the fourth vertex). Define the integer difference vectors $\ell := a - c$ and $\ell' := a' - c'$ in $\mathbb{Z}^n$. We claim that $\ell - \ell' \ne 0$ in $\mathbb{Z}^n$:

- Suppose $\ell = \ell'$, so $\Delta a := a - a'$ equals $\Delta c := c - c'$ over $\mathbb{Z}^n$.
- If $a = a'$ or $c = c'$, then $\Delta a = \Delta c = 0$, hence $b = (p - 1)\mathbf{1} - a - c = b'$, contradicting $e \ne e'$.
- If $b = b'$, then $a + c = (p - 1)\mathbf{1} - b = a' + c'$ over $\mathbb{Z}^n$, so $\Delta a + \Delta c = 0$; combined with $\Delta a = \Delta c$ this gives $\Delta a = \Delta c = 0$, again contradicting $e \ne e'$.
- If $D(a, b, c) = D(a', b', c')$ in $\mathbb{F}_p^n$, then in $\mathbb{F}_p^n$ we have

  $$
  0 = \Delta D = \frac{3\Delta c - \Delta a}{2} = \frac{3\Delta a - \Delta a}{2} = \Delta a.
  $$

  Because $a, a' \in \{0, \dots, p - 1\}^n$ are canonical digit representatives, $a \equiv a' \pmod{p}$ implies $a = a'$ over $\mathbb{Z}^n$, hence $\Delta c = \Delta a = 0$ and $b = b'$, contradicting $e \ne e'$.

Thus $\ell - \ell' \ne 0$ in $\mathbb{Z}^n$ in every collision case. Moreover, every coordinate of $\ell - \ell' = (a - a') - (c - c')$ has absolute value at most $2(p - 1) < q$, so $\ell - \ell' \not\equiv 0 \pmod{q}$.

Joint survival of $e$ and $e'$ requires $A(a) = C(c)$ and $A(a') = C(c')$, i.e.,

$$
(u - v) + \alpha \cdot \ell = 0 \qquad \text{and} \qquad (u - v) + \alpha \cdot \ell' = 0 \qquad \text{in } \mathbb{F}_q.
$$

Subtracting gives $\alpha \cdot (\ell - \ell') = 0$. Since $\ell - \ell' \ne 0$ in $\mathbb{F}_q^n$ and $u - v$ is independent of $\alpha$, the two linear equations in $(u - v, \alpha)$ are linearly independent over $\mathbb{F}_q$, so the unconditional probability that both $e$ and $e'$ survive is at most $q^{-2}$.

**Step 5: Deletion, clean-first-three isolation, and limiting rate.** Delete a surviving candidate $e \in V$ whenever it has any counted conflict (a first-three conflict with another surviving edge in $U$, or a fourth-coordinate conflict with another surviving candidate in $V$). The expected number of surviving candidates is $|V| \cdot |B|/q^2$, whereas the expected number of deleted candidates is at most $|V| \cdot \mathrm{poly}(n) 2^{n(h - s_{\ast})} \cdot q^{-2}$. Their ratio is at most

$$
\frac{\mathrm{poly}(n)\, 2^{n(h - s_{\ast})}}{|B|} = \frac{\mathrm{poly}(n)\, 2^{n(h - s_{\ast})}}{2^{n(h - s_{\ast} + \varepsilon) - o(n)}} = 2^{-n\varepsilon + o(n)} \to 0.
$$

For sufficiently large $n$, there therefore exists a choice of $(u, v, \alpha)$ leaving at least

$$
\frac{|V|\,|B|}{2q^2} \ge \frac{2^{nh}}{\mathrm{poly}(n)} \cdot q^{-1 - o(1)} = 2^{n(s_{\ast} - \varepsilon) - o(n)}
$$

undeleted candidate rows.

We verify that these retained rows form a four-colored 4-AP matching with a clean first-three projection:
1. *Column injectivity:* No two retained rows share a vertex in any of the four columns, since any such pair of surviving candidates in $V$ would have triggered deletion of both.
2. *Clean first-three projection and no cross-row 4-APs:* Let $(a, -b/2, c + \mathbf{1})$ be any 3-AP formed from retained vertices in the first three columns. Then $(a, b, c) \in U$ and all three of its vertices survived the hash, regardless of its joint type. Because $a$ belongs to a unique retained candidate $e = (a, b_0, c_0) \in V$, if $(a, b, c) \ne e$ then $(a, b, c)$ would be a surviving edge in $U$ colliding with $e$ in the first column, which would have deleted $e$. Hence $(a, b, c) = e$: the first three columns contain only the designated 3-AP triples. For any cross-row 4-AP assembled from retained vertices, its first three coordinates must therefore come from a single retained row $i$, which uniquely prescribes its fourth coordinate $D$; fourth-column injectivity then forces the fourth entry to come from row $i$ as well.

Taking $n$-th roots and letting $n \to \infty$ along multiples of the denominator of $P$ (filling intermediate dimensions by zero-coordinate padding, which shifts the count by at most a bounded factor) gives $L_{p,4} \ge 2^{s_{\ast} - \varepsilon}$. Letting $\varepsilon \to 0^+$ yields $L_{p,4} \ge 2^{\min\{H(\nu), H(\eta)\}}$. $\square$

---

### 4.2 Proof outline of Theorem 2 and closed-form check at $p = 5$

A complete, self-contained proof of Theorem 2 (`C03`) is given in the companion note [`fourth-completion-all-primes.md`](fourth-completion-all-primes.md), with every finite and interval computation certified by [`verifiers/fourth_completion/verify_all.py`](../verifiers/fourth_completion/verify_all.py). Here we present the four-step proof architecture and an elementary hand-verifiable illustration at $p = 5$.

#### Four-step architecture across all primes $p \ge 5$

1. **Exact fibre count and KL variational lower bound (all primes $p \ge 5$).** Since $2$ is invertible modulo $p$, the fourth-completion map $D(a, b, c) = (3(c + 1) - a)/2 \bmod p$ has the same fibres as $T(a, b, c) := 3c - a \bmod p$, so $H(\eta_p) = H(T_\# P_p^{\ast})$. For any residue $t \in \mathbb{Z}/p\mathbb{Z}$ and each $c \in \{0, \dots, p - 1\}$, define $a(c) := (3c - t) \bmod p$ and $b(c) := (t - 1 - 4c) \bmod p$ in $\{0, \dots, p - 1\}$. Because $p \ge 5$ is prime, $3$ and $-4$ are units modulo $p$, so $c \mapsto a(c)$ and $c \mapsto b(c)$ both permute $\{0, \dots, p - 1\}$. Thus

   $$
   \sum_{c=0}^{p-1} \bigl(a(c) + b(c) + c\bigr) = \frac{3p(p - 1)}{2}.
   $$

   Each summand lies in $[0, 3p - 3]$ and is congruent to $-1 \pmod{p}$, hence equals either $p - 1$ or $2p - 1$. Letting $N_1$ count how many indices $c$ give $p - 1$ yields $N_1(p - 1) + (p - N_1)(2p - 1) = 3p(p - 1)/2$, forcing $N_1 = (p + 1)/2$. Every fibre $T^{-1}(t) \cap S_p$ therefore has **exact cardinality** $K := (p + 1)/2$, and $|S_p| = pK = p(p + 1)/2$.

   By the chain rule for Shannon entropy, conditioning on $T$ loses at most $\log_2 K$ bits:

   $$
   H(\eta_p) = H(P_p^{\ast}) - H(P_p^{\ast} \mid T) \ge H(P_p^{\ast}) - \log_2 K \ge H(R) - \log_2 K
   $$

   for **any** feasible coupling $R$ on $S_p$ with all three marginals equal to $\nu_p$. Since $\log_2 |S_p| - H(R) = D_{\mathrm{KL}}(R \Vert \mathrm{Unif}(S_p)) / \ln 2$ (with $D_{\mathrm{KL}}$ in nats), $|S_p|/K = p$, and $H(\nu_p) = \log_2 \Gamma_{p,3}$, subtracting $H(\nu_p)$ gives the variational certificate

   $$
   \Delta_p \ge \frac{\ln(p / \Gamma_{p,3}) - D_{\mathrm{KL}}(R \Vert \mathrm{Unif}(S_p))}{\ln 2}.
   $$

2. **Finite range $5 \le p \le 251$ (exact `Fraction` arithmetic).** In [`verify_finite.py`](../verifiers/fourth_completion/verify_finite.py), iterative scaling proposes an integer potential $w_0, \dots, w_{p-1} \ge 1$ defining a symmetric rational product law $Q(a,b,c) = w_a w_b w_c / W$ on $S_p$ whose marginal $m$ closely matches $\nu_p$. Using exact `Fraction` arithmetic and 75-bit integer Horner brackets for $\theta_p$, the residual $\delta = \nu_p - m$ is repaired exactly via explicit signed permutation-orbit differences $B_i$ ($2 \le i \le p - 1$) satisfying $3\,\mathrm{marg}(B_i) = (e_i - e_{i-1}) - (e_1 - e_0)$ and $|B_i| \le 1$ pointwise, yielding a strictly positive feasible coupling $R > 0$ on $S_p$. Pure-`Fraction` `atanh` logarithm enclosures certify $\Delta_p > 0.10185\text{ bits}$ (specifically $\ge 0.10185218\text{ bits}$ at $p = 251$) across all $52$ primes $5 \le p \le 251$.

3. **Continuum Binomial lift ($p \ge 251$).** Put $N = p - 1 \ge 250$, $h = 1/(p + 1) \in (0, 1/252]$, and $L = (p + 1)(1 - \theta_p)$. On $[0, 1]$, the continuous probability density

   $$
   f(x) = f(1)\bigl(1 - hL(1 - x)\bigr)^{-1/h} = f(1)\bigl(\theta_p + (1 - \theta_p)x\bigr)^{-(p+1)}
   $$

   pushes forward under the Markov kernel $\mathrm{Binomial}(p - 1, x)$ to the discrete geometric law $\nu_p$ identically (verified directly by the substitution $t = x / (\theta_p + (1 - \theta_p)x)$). Over $h \in [0, 1/252]$, [`continuum_parameters.py`](../verifiers/fourth_completion/continuum_parameters.py) encloses $\ln(p / \Gamma_{p,3}) > 0.166\text{ nats}$ uniformly.

4. **Symmetric 2-simplex Multinomial lift and KL contraction ($p \ge 251$).** On the continuous 2-simplex $\Delta_2 = \{(x, y, z) \in \mathbb{R}_{\ge 0}^3 : x + y + z = 1\}$ (where the uniform distribution has constant density $2$), one constructs a strictly positive permutation-symmetric density

   $$
   q(x, y, z) = f(1)\left[6\left(\frac{yz}{(1 - x)^3} + \frac{zx}{(1 - y)^3} + \frac{xy}{(1 - z)^3}\right) + G(1 - x) + G(1 - y) + G(1 - z)\right]
   $$

   whose single-coordinate marginals equal $f$. The remaining one-variable integral equation $(\mathcal{L}G)(u) = m(u) - 1 - 6u^2$ (with $m(u) = (1 - hLu)^{-1/h}$) is solved via a centered Taylor series at $u = 1/2$ whose $j = 1$ compatibility holds automatically by orthogonality against the cokernel $u - 2/3$. Across 64 rational $h$-subintervals covering $[0, 1/252]$, [`continuum_coefficients.py`](../verifiers/fourth_completion/continuum_coefficients.py) and [`continuum_entropy.py`](../verifiers/fourth_completion/continuum_entropy.py) certify $G(u) > 0.09812 > 0$ on $[0, 1]$ and—via outward-rounded 32-digit `Decimal` interval integration on a straightened $96 \times 96$ grid—prove $D_{\mathrm{KL}}(q \Vert 2) < 0.149724\text{ nats}$.

   Pushing $q$ through the Markov kernel $\mathrm{Multinomial}(p - 1; x, y, z)$ produces a strictly positive feasible coupling $R > 0$ on $S_p$ with marginals $\nu_p$, while sending the uniform density $2$ to $\mathrm{Unif}(S_p)$. By the data-processing inequality for KL divergence,

   $$
   D_{\mathrm{KL}}(R \Vert \mathrm{Unif}(S_p)) \le D_{\mathrm{KL}}(q \Vert 2) < 0.149724\text{ nats}.
   $$

   Combining this with $\ln(p / \Gamma_{p,3}) > 0.166\text{ nats}$ and $\ln 2 < 0.7$ yields

   $$
   \Delta_p > \frac{0.166 - 0.149724}{0.7} > 0.023\text{ bits} \qquad (\text{every prime } p \ge 251).
   $$

#### Elementary closed-form illustration at $p = 5$

At $p = 5$ ($\Gamma_{5,3} \approx 4.461577766$), the strict slack $\Delta_5 > 0$ reduces to a four-variable hand calculation requiring no computer assistance. The simplex $S_5 = \{(a, b, c) \in \{0, \dots, 4\}^3 : a + b + c = 4\}$ partitions into four permutation orbits, represented by $(4,0,0)$, $(3,1,0)$, $(2,2,0)$, and $(2,1,1)$ (of sizes $3, 6, 3, 3$ respectively). Denote their total probability masses under a permutation-symmetric law on $S_5$ by $A, B, C, D_{\ast}$.

For any common marginal $\nu$ of mean $4/3$, matching the single-coordinate probabilities of digits $4, 3, 0$ uniquely determines the four orbit masses:

$$
A = 3\nu(4), \qquad B = 3\nu(3), \qquad C = 3\nu(0) - 2A - B, \qquad D_{\ast} = 1 - A - B - C.
$$

Symmetrizing any feasible law preserves $\nu$ and cannot decrease Shannon entropy, so this unique symmetric law is necessarily $P_5^{\ast}$. For $p = 5$, substituting $c = 4 - a - b$ into $D(a, b, c) = (3(c + 1) - a)/2 \bmod 5$ gives $3(5 - a - b) - a \equiv a + 2b \equiv 2(3a + b) \pmod{5}$, so $D(a, b, c) \equiv 3a + b \pmod{5}$.

Here $\theta_5 \in (0.704, 0.705)$ is the unique positive root of $8t^4 + 5t^3 + 2t^2 - t - 4 = 0$. Enclosing $\nu_5(j) = \theta_5^j / Z_5(\theta_5)$ gives

$$
0.261 < A < 0.267, \qquad 0.369 < B < 0.378, \qquad 0.156 < C < 0.186, \qquad D_{\ast} > 0.
$$

Evaluating $3a + b \bmod 5$ across the ordered triples in the four orbits produces residue histograms $(1, 0, 1, 0, 1)$ on $400$ and $211$, $(1, 2, 0, 2, 1)$ on $310$, and $(0, 1, 1, 1, 0)$ on $220$. Summing orbit contributions gives

$$
\eta_5(0) = \eta_5(4) = \frac{1 - C}{3} - \frac{B}{6}, \qquad \eta_5(1) = \eta_5(3) = \frac{B + C}{3}, \qquad \eta_5(2) = \frac{1 - B}{3}.
$$

From the brackets above, $\max_{i} \eta_5(i) < 0.22$, whereas evaluating $Z_5(t) t^{-4/3}$ at $t = 0.7$ gives $\Gamma_{5,3} \le Z_5(0.7)(0.7)^{-4/3} < 9/2$. Therefore

$$
2^{H(\eta_5)} \ge \bigl(\max_i \eta_5(i)\bigr)^{-1} > \frac{50}{11} > \frac{9}{2} > 2^{H(\nu_5)} = \Gamma_{5,3},
$$

proving $H(\eta_5) > H(\nu_5)$ directly by hand.

---

### 4.3 Proof of Theorem 1 (Rational product-law approximation and clean-projection exactness)

We now assemble Proposition 1 and Theorem 2 to prove Theorem 1.

**Part A (Lower bound with clean first-three projection).** Fix a prime $p \ge 5$. By Theorem 2, the polytope of probability distributions on $S_p$ with all three marginals equal to $\nu_p$ is nonempty (containing the strictly positive coupling $R > 0$) and compact; strict concavity of Shannon entropy guarantees a unique maximizer $P_p^{\ast}$, which is invariant under coordinate permutations.

We first confirm that $P_p^{\ast}$ is strictly positive on every triple of $S_p$. Indeed, if $P_p^{\ast}$ vanished on some triple of $S_p$, then moving along the convex segment $(1 - t)P_p^{\ast} + tR$ as $t \to 0^+$ would remain feasible and increase Shannon entropy at rate $\Omega(t \log(1/t))$ on the zero coordinates while changing it by only $O(t)$ on the positive coordinates, contradicting maximality of $P_p^{\ast}$.

Interior positivity of $P_p^{\ast}$ allows differentiation of $H(P)$ along every direction in the kernel of the three-marginal linear map. Orthogonality of $\nabla H(P_p^{\ast})$ to that kernel expresses $\log P_p^{\ast}(a, b, c)$ as a constant plus a sum of three single-digit functions. Averaging over the six coordinate permutations and exponentiating yields a strictly positive real vector $\phi \in \mathbb{R}_{>0}^p$ such that

$$
P_p^{\ast}(a, b, c) = \frac{\phi_a \phi_b \phi_c}{Z} \qquad ((a, b, c) \in S_p).
$$

Choose a sequence of positive rational vectors $\phi^{(k)} \in \mathbb{Q}_{>0}^p$ converging entrywise to $\phi$ as $k \to \infty$, and let $P^{(k)}$ be the resulting normalized rational product laws on $S_p$, with common marginal $\nu^{(k)}$ and fourth-completion pushforward $\eta^{(k)} = D_\# P^{(k)}$. By the remark following Proposition 1, each $P^{(k)}$ maximizes joint entropy among all distributions on $S_p$ with marginal $\nu^{(k)}$. As $k \to \infty$, $(P^{(k)}, \nu^{(k)}, \eta^{(k)}) \to (P_p^{\ast}, \nu_p, \eta_p)$. By continuity of finite-alphabet Shannon entropy and Theorem 2 ($\Delta_p = H(\eta_p) - H(\nu_p) > 0$), we have $H(\eta^{(k)}) > H(\nu^{(k)})$ for all sufficiently large $k$. Applying Proposition 1 to each such $P^{(k)}$ gives clean-first-three 4-AP matchings achieving

$$
L_{p,4} \ge 2^{H(\nu^{(k)})}.
$$

Letting $k \to \infty$ yields $L_{p,4} \ge 2^{H(\nu_p)} = \Gamma_{p,3}$. Reversing the four columns of every row via $(x_0, x_1, x_2, x_3) \mapsto (x_3, x_2, x_1, x_0)$ preserves 4-APs and transfers the construction to matchings with a clean last-three projection.

**Part B (Clean-projection upper bound and exactness).** Conversely, suppose a four-colored 4-AP matching of size $r$ in $\mathbb{F}_p^n$ has a clean projection on three specified columns $0 \le i < j < k \le 3$. Every designated row satisfies the induced three-term linear equation

$$
(k - j)x_i - (k - i)x_j + (j - i)x_k = 0,
$$

whose three coefficients are all nonzero modulo $p$ (since $p \ge 5$ and $1 \le j - i, k - j, k - i \le 3$), and by the clean-projection assumption no cross-row triple solves this equation. Rescaling the three columns by these nonzero coefficients produces a tri-colored sum-free family of size $r$ in $\mathbb{F}_p^n$. Taking $t$-fold Cartesian powers yields a tri-colored sum-free family of size $r^t$ in $\mathbb{F}_p^{nt}$, so the Blasiak et al. upper bound [1] gives $r^t \le 3\Gamma_{p,3}^{nt}$ for every $t \ge 1$. Taking $t$-th roots and letting $t \to \infty$ forces $r \le \Gamma_{p,3}^n$.

Combined with Part A, this proves that $\Gamma_{p,3}$ is the exact exponential growth rate within the clean-first-three subclass and within the clean-last-three subclass separately. At $p = 5$, the four affine maps $t \mapsto 4 + u(t - 4)$ ($u \in \mathbb{F}_5^\times$) preserve $\{0, 1, 2, 3\}$ as a set and act transitively on the four column positions (sending any progression index set to another up to affine re-indexing of the progression parameter), transferring exactness to every specified three-column projection. In particular, any four-colored 4-AP matching of size exceeding $\Gamma_{p,3}^n$ must contain mixed 3-APs in *both* its first-three and last-three projections whose fourth completions lie outside the remaining column. $\square$

---

## 5. A finitary quadratic-norm transfer construction

Theorem 1 requires opening up the internal type-class structure of the KSS construction. In this section we present a completely independent **finitary black-box transfer**: it takes *any* four-colored sum-free family in an extension field $\mathbb{F}_{p^h}$ (with no assumptions on how that family was constructed) and produces an induced four-colored 4-AP matching in $\mathbb{F}_p^{2h}$.

**Theorem 3 (Finitary quadratic-norm transfer).** Fix a prime $p \ge 5$ and put $q = p^h$. If there exists a four-colored sum-free family of size $s$ in the additive group of $\mathbb{F}_q$, then

$$
M_{p,4}(2h) \ge \frac{(q - 1)^2(q + 1)}{6q^2}\, s.
$$

In particular, substituting the Lovász–Sauermann lower bound [5, Theorem 1.3] yields, for every dimension $m \ge 1$,

$$
M_{p,4}(m) \ge \bigl(\sqrt{p\Gamma_{p,4}}\bigr)^m \exp\bigl(-O_p(\sqrt{m})\bigr).
$$

### 5.1 Comparison with Theorem 1: $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ at every prime $p \ge 5$

As an asymptotic lower bound on $L_{p,4}$, Theorem 1 strictly outperforms Theorem 3 at **every** prime $p \ge 5$:

$$
\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}} \qquad (\text{every prime } p \ge 5).
$$

Asymptotically as $p \to \infty$, $\Gamma_{p,3}/p \to c_3 \approx 0.841434$, whereas $\sqrt{p\Gamma_{p,4}}/p \to \sqrt{c_4} \approx 0.815202$. To verify the strict inequality uniformly for all primes $p \ge 5$:

1. *Uniform lower bound.* Let $J \sim \mathrm{Unif}\{0, \dots, p - 1\}$, $X = J/(p - 1)$, and $U \sim \mathrm{Unif}[0, 1]$. For every $t \in [0, 1]$, the difference $\mathbb{E}[(X - t)_+] - \mathbb{E}[(U - t)_+]$ is piecewise strictly concave between adjacent grid nodes $t = k/(p - 1)$ ($0 \le k \le p - 1$) and equals $\frac{k(p - 1 - k)}{2p(p - 1)^2} \ge 0$ at every grid node. Thus $X \succeq_{\mathrm{cx}} U$ in convex order; applying this to the convex functions $x \mapsto e^{-Lx}$ gives $\Gamma_{p,3}/p > c_3 > 0.841434$ for every $p \ge 2$.
2. *Analytic tail* ($p \ge 47$). Evaluating $\Gamma_{p,4}/p$ at the test point $t_4 = e^{-L/p}$ with $L = 18/5$ and applying midpoint convexity of $x \mapsto e^{-Lx}$ on each interval $[j/p, (j + 1)/p]$ yields

   $$
   \frac{\Gamma_{p,4}}{p} \le e^{L/4 + L/(4p)}\,\frac{1 - e^{-L}}{L},
   $$

   which is strictly decreasing in $p$ and certifies $\sqrt{\Gamma_{p,4}/p} < 0.823045 < c_3$ for every $p \ge 47$.
3. *Finite primes $5 \le p \le 43$.* The script [`verify_all.py`](../verifiers/fourth_completion/verify_all.py) checks all $12$ primes $5 \le p \le 43$ directly in exact `Fraction` arithmetic using rational brackets on $\theta_p$ and rational test points $t_4 \in (0, 1)$.

### 5.2 Prescribing the four norm values

We now prove Theorem 3. Suppose we are given a four-colored sum-free family $\{(y_{i,0}, y_{i,1}, y_{i,2}, y_{i,3})\}_{i=1}^s$ in $(\mathbb{Z}/p\mathbb{Z})^h \cong (\mathbb{F}_q, +)$: that is, $\sum_{j=0}^3 y_{i_j, j} = 0$ holds if and only if $i_0 = i_1 = i_2 = i_3$. Note that each column is automatically injective, because a repeated entry could be substituted into an existing row to form a cross-row solution.

Divide the four columns by the nonzero scalars $1, -3, 3, -1 \in \mathbb{F}_p^\times \subseteq \mathbb{F}_q^\times$, respectively (valid since $p \ge 5$). In the rescaled family $\{(u_{i,0}, u_{i,1}, u_{i,2}, u_{i,3})\}_{i=1}^s$, the third-difference equation

$$
u_0 - 3u_1 + 3u_2 - u_3 = 0
$$

is solved if and only if all four entries come from the same row. Because $2$ and $3$ are invertible in $\mathbb{F}_q$, a quadruple $(u_0, u_1, u_2, u_3) \in \mathbb{F}_q^4$ satisfies $u_0 - 3u_1 + 3u_2 - u_3 = 0$ if and only if it equals the evaluation at $j = 0, 1, 2, 3$ of a unique quadratic polynomial $\alpha + \beta j + \gamma j^2 \in \mathbb{F}_q[j]$.

Draw a uniformly random quadratic polynomial $Q(j) = \alpha_0 + \beta_0 j + \gamma_0 j^2$ with independent uniform coefficients $(\alpha_0, \beta_0, \gamma_0) \in \mathbb{F}_q^3$, and add $(Q(0), Q(1), Q(2), Q(3))$ to **every** row of the rescaled family. This translates each column bijectively, preserves the equation $u_0 - 3u_1 + 3u_2 - u_3 = 0$ and its solution set, and makes the coefficient triple $(\alpha_i, \beta_i, \gamma_i)$ of each individual row $i$ uniform in $\mathbb{F}_q^3$.

Retain all rows whose shifted quadratic polynomial $\alpha + \beta j + \gamma j^2$ satisfies:
1. $\alpha \ne 0$, and
2. the discriminant $\Delta := \beta^2 - 4\alpha\gamma$ is a **nonsquare** in $\mathbb{F}_q$ (in particular $\Delta \ne 0$).

For any fixed $\alpha \ne 0$ and $\beta \in \mathbb{F}_q$, as $\gamma$ varies uniformly over $\mathbb{F}_q$, $\Delta = \beta^2 - 4\alpha\gamma$ is uniform over $\mathbb{F}_q$ and hence is a nonsquare with probability $(q - 1)/(2q)$. Multiplying by $(q - 1)/q$ for $\alpha \ne 0$, each row survives with probability $(q - 1)^2 / (2q^2)$. By linearity of expectation, there exists a fixed shift $Q$ retaining at least $\frac{(q - 1)^2}{2q^2} s$ rows.

### 5.3 Lifting one row to $\mathbb{F}_{q^2}$ and eliminating conjugate orientations

Let $E := \mathbb{F}_{q^2} \cong \mathbb{F}_p^{2h}$ be the quadratic extension of $\mathbb{F}_q$, with Frobenius conjugation $\bar{z} := z^q$, trace $\mathrm{Tr}(z) := z + \bar{z} \in \mathbb{F}_q$, and norm $N(z) := z\bar{z} \in \mathbb{F}_q$.

For each retained row with quadratic polynomial $\alpha + \beta j + \gamma j^2$, consider the quadratic equation

$$
Z^2 - (\beta/\alpha) Z + \gamma/\alpha = 0.
$$

Its discriminant is $\Delta / \alpha^2$, which is a nonsquare in $\mathbb{F}_q$, so its two roots are a pair of distinct conjugate elements $z, \bar{z} \in E \setminus \mathbb{F}_q$. Choose one root $z$ for this row. For every $x \in E$ on the norm shell $N(x) = \alpha$, the four-term arithmetic progression

$$
\bigl(x(1 + jz)\bigr)_{j=0}^3 \in E^4
$$

has norms $N(x(1 + jz)) = N(x)(1 + j\,\mathrm{Tr}(z) + j^2 N(z)) = \alpha + \beta j + \gamma j^2$ for $j = 0, 1, 2, 3$. Since $N : E^\times \to \mathbb{F}_q^\times$ is surjective with kernel of order $q + 1$, the shell $\{x \in E : N(x) = \alpha\}$ has exactly $q + 1$ points. Moreover, $z \notin \mathbb{F}_q$ implies $1 + jz \ne 0$ for $j \in \{0, 1, 2, 3\}$, so each column $x \mapsto x(1 + jz)$ is injective on the shell.

Conversely, suppose $(x + jd)_{j=0}^3 \in E^4$ is *any* 4-AP whose four norms equal $\alpha + \beta j + \gamma j^2$ for $j = 0, 1, 2, 3$. Then $N(x) = \alpha \ne 0$, and the two polynomials of degree at most $2$,

$$
N(x + jd) = \alpha\bigl(1 + j\,\mathrm{Tr}(d/x) + j^2 N(d/x)\bigr) \qquad \text{and} \qquad \alpha + \beta j + \gamma j^2
$$

agree at the four (in fact three suffice) distinct points $j = 0, 1, 2, 3$ in $\mathbb{F}_q$, so their coefficients match identically. Hence $\mathrm{Tr}(d/x) = \beta/\alpha$ and $N(d/x) = \gamma/\alpha$, which forces $d/x \in \{z, \bar{z}\}$. Thus there are **only two possible orientations**: the chosen orientation $d = xz$ and the conjugate orientation $d = x\bar{z}$.

To eliminate cross-row progressions using the conjugate orientation, define $v := (1 + \bar{z})/(1 + z) \in E$. Then $N(v) = 1$ and $v \ne 1$ (since $z \ne \bar{z}$). Form an undirected graph on the shell $\{x \in E : N(x) = \alpha\}$ by joining each $x$ to $vx$ (and hence also to $v^{-1}x$). Every vertex in this graph has degree at most $2$, so a greedy independent set $I$ on the shell has size at least $(q + 1)/3$ (selecting a vertex removes at most $3$ vertices: itself and at most $2$ neighbors). Keep only the lifted rows

$$
\bigl(x(1 + jz)\bigr)_{j=0}^3 \qquad (x \in I).
$$

If a conjugate-orientation progression $(x(1 + j\bar{z}))_{j=0}^3$ started at some $x \in I$ and hit a retained vertex in the second column ($j = 1$), then its second entry $x(1 + \bar{z}) = (vx)(1 + z)$ would force $vx \in I$, contradicting that $I$ is an independent set.

### 5.4 Verifying the induced matching property

Take the union of the lifted rows $(x(1 + jz))_{j=0}^3$ ($x \in I$) over all retained base rows, and let $(w_0, w_1, w_2, w_3) \in E^4$ be any 4-AP whose entries lie in the four respective columns of this union. Because the norm of an affine-linear function $j \mapsto w_0 + jd$ is quadratic in $j$, its four norms $(N(w_0), N(w_1), N(w_2), N(w_3))$ satisfy the third-difference equation $u_0 - 3u_1 + 3u_2 - u_3 = 0$ in $\mathbb{F}_q$.

By construction of the base family, all four norms must come from a single retained base row $i$. Because distinct base rows have injective columns—and hence disjoint norm shells in every fixed column—all four vertices $w_0, w_1, w_2, w_3$ must have been lifted from that same base row $i$. The orientation analysis of Section 5.3 therefore applies within base row $i$: the independent-set filter excludes the conjugate orientation $\bar{z}$, forcing $w_j = w_0(1 + jz)$ for all $j = 0, 1, 2, 3$. Thus the entire progression is uniquely determined by $w_0 \in I_i$, proving both column injectivity and the absence of cross-row 4-APs across the union.

Multiplying the at least $\frac{(q - 1)^2}{2q^2} s$ retained base rows by at least $(q + 1)/3$ lifts per row establishes the finite inequality

$$
M_{p,4}(2h) \ge \frac{(q - 1)^2(q + 1)}{6q^2}\, s.
$$

Substituting the Lovász–Sauermann bound $s \ge \Gamma_{p,4}^{h - O_p(\sqrt{h})}$ [5, Theorem 1.3] yields $M_{p,4}(2h) \ge (\sqrt{p\Gamma_{p,4}})^{2h} \exp(-O_p(\sqrt{h}))$ for even dimensions $m = 2h$. Appending a fixed zero coordinate to all four columns handles odd dimensions $m = 2h + 1$, absorbing a constant factor depending only on $p$. $\square$

---

## 6. Faithful partition rank, unweighted subrank, and open questions

### 6.1 Exponential lower bound on faithful partition rank

Fix a prime $p \ge 5$ and an arbitrary coefficient field $K$. Let $F_K(n)$ denote the minimum partition rank (in the sense of Naslund [7]) over all $4$-tensors in $(K^{p^n})^{\otimes 4}$ supported *exactly* on the set of four-term arithmetic progressions in $\mathbb{F}_p^n$ (so every 4-AP entry is a nonzero scalar in $K$, and every non-4-AP entry is zero). Let $D_K(n)$ denote the minimum partition rank when nonzero entries are prescribed only on nontrivial 4-APs (those with pairwise distinct coordinates), while constant progressions $(x, x, x, x)$ may carry arbitrary values in $K$.

**Corollary 1 (Faithful partition-rank lower bound).** For every prime $p \ge 5$, every coefficient field $K$, and every $n \ge 1$,

$$
D_K(n) \le F_K(n) \le D_K(n + 1) \qquad \text{and} \qquad M_{p,4}(n) \le F_K(n) \le p^n.
$$

Consequently, $D_K(n)$ and $F_K(n)$ share the same lower and upper exponential growth rates, and by Theorem 1 both lower exponential growth rates satisfy

$$
\liminf_{n \to \infty} D_K(n)^{1/n} = \liminf_{n \to \infty} F_K(n)^{1/n} \ge \Gamma_{p,3}
$$

for **every prime $p \ge 5$ and every coefficient field $K$** (while Theorem 3 yields the independent finitary lower base $\sqrt{p\Gamma_{p,4}}$).

*Proof.* The inequalities $D_K(n) \le F_K(n) \le p^n$ follow immediately from relaxing the constraint on constant progressions and expanding along the first leg. To prove $F_K(n) \le D_K(n + 1)$, append the four distinct tags $0, 1, 2, 3 \in \mathbb{F}_p$ in a new $(n + 1)$-st coordinate to the four legs respectively: every 4-AP in $\mathbb{F}_p^n$ (including constant ones) lifts to a distinct-entry 4-AP in $\mathbb{F}_p^{n+1}$, so restricting a tensor realizing $D_K(n + 1)$ to these tagged slices yields a tensor realizing $F_K(n)$ without increasing partition rank. Finally, for any four-colored 4-AP matching of size $m$ in $\mathbb{F}_p^n$, restricting any faithful 4-AP tensor to the four column vertex sets produces an $m \times m \times m \times m$ diagonal tensor with $m$ nonzero entries, whose partition rank equals $m$ [7, Lemma 11]. Since coordinate restriction cannot increase partition rank, $M_{p,4}(n) \le F_K(n)$. Applying Theorem 1 completes the proof. $\square$

Karingula and Lovett [3, §§1.3 and 3.4] proved full slice rank for faithful weightings of the 4-AP relation and asked for the minimum exponential growth rate of partition rank over all faithful weightings. Corollary 1 upgrades the lower bound on their question to $\Gamma_{p,3}$ across all primes $p \ge 5$ and all coefficient fields $K$.

### 6.2 Unweighted subrank in characteristic $p$, single-copy context, and open problems

The contrast between *all faithful weightings* and the *unweighted $0/1$ indicator* in characteristic $p$ is sharp:

- **Unweighted indicator in characteristic $p$:** In our companion manuscript [*Asymptotic subrank of tensors supported on four linear forms*](asymptotic-subrank-of-four-linear-forms.md), we prove that for every prime $p \ge 5$ and every field $K$ of characteristic $p$, the unweighted $0/1$ 4-AP tensor $T_{4\text{-AP}} \in (K^p)^{\otimes 4}$ has full asymptotic subrank $\widetilde{Q}_K(T_{4\text{-AP}}) = p$ after linear basis changes, forcing $\lim_{n \to \infty} \mathrm{prank}_K(T_{4\text{-AP}}^{\otimes n})^{1/n} = p$. Thus any proof of an upper bound $L_{p,4} < p$ via partition rank cannot use the unweighted indicator tensor in characteristic $p$ directly.
- **Single-copy barriers:** At a single copy ($n = 1$), progression laws face a linear rank surcharge of $3/2$ (Claim `C01`), while the harmonic versus non-harmonic sum–difference comparison separates $11/6$ from $[1.8404\ldots, 2)$ (Claims `C02`, `C04b`; see [`claims/`](../claims/)).
- **Comparison with one-set constructions:** For comparison at $p = 5$, Führer and Taranchuk's one-set line-free construction [2, Corollary 6.1] gives a four-colored 4-AP matching of base $5^{5/6} \approx 3.8236$ by using constant rows $(x, x, x, x)$, whereas Theorem 1 gives base $\Gamma_{5,3} \approx 4.4616$ (and Theorem 3 gives $\sqrt{5\Gamma_{5,4}} \approx 4.3786$).
- **Origin note:** The distinction between induced matchings on actual point sets and diagonal tensors obtained by linear restriction grew out of our investigation of OpenAI's geometric cost for sharing information among tensor sites [9], which motivated the question studied here.

**Open problem.** Determine the unrestricted four-colored 4-AP matching rate $L_{p,4} \in [\Gamma_{p,3}, p]$ for primes $p \ge 5$. In particular, is $L_{p,4} > \Gamma_{p,3}$ for any prime $p \ge 5$ (which by Theorem 1 would require matchings containing mixed 3-APs in both their first-three and last-three projections), or is $L_{p,4} < p$?

---

## 7. Reproducing the certificates

From the repository root, run the standard-library all-primes certificate bundle with Python 3.9+ and assertions enabled (without `-O`):

```console
python verifiers/fourth_completion/verify_all.py
```

The script checks all components of Theorem 2 (`C03`) and the rate comparison of Theorem 3 without external dependencies:
1. **Finite range** ($5 \le p \le 251$, `verify_finite.py`): pure-`Fraction` signed-orbit repair and `atanh` logarithm enclosures certifying $\Delta_p > 0.10185\text{ bits}$ (minimum $\ge 0.10185218\text{ bits}$ at $p = 251$) for all $52$ primes.
2. **Continuum tail** ($p \ge 251$, `continuum_parameters.py`, `continuum_coefficients.py`, `continuum_entropy.py`): rational interval subdivision over $64$ subintervals of $h \in [0, 1/252]$ and outward-rounded 32-digit `Decimal` interval integration on a $96 \times 96$ grid certifying $\min_{u \in [0,1]} G(u) > 0.09812$, $D_{\mathrm{KL}}(q \Vert 2) < 0.149724\text{ nats}$, $\ln(p / \Gamma_{p,3}) > 0.166\text{ nats}$, and hence $\Delta_p > 0.023\text{ bits}$.
3. **Norm-transfer comparison (`verify_norm_comparison`):** pure-`Fraction` verification of $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ via $c_3 > 0.841434$, midpoint convexity at $L = 18/5$ for $p \ge 47$ ($\sqrt{\Gamma_{p,4}/p} < 0.823045$), and direct rational brackets for all $12$ primes $5 \le p \le 43$.

The [legacy prime-specific and small-field norm checks](../scripts/) (`check_four_ap_five_optimizer.py`, `check_four_ap_seven_optimizer.py`, `check_four_ap_product_laws.py`, `check_four_ap_norm.py`) are also preserved in `scripts/`.

---

## 8. AI Contributions and Workflow

To provide a transparent account of how this work was developed, we document the roles of the human author and the AI systems used across mathematical development, certificate verification, auditing, and exposition:

- **Human direction and responsibility (Justin Bronder):** Formulated the research direction and problem framing, established the verification and epistemic-reporting standards (requiring exact rational and outward-rounded interval certificates and explicit scope boundaries), orchestrated the multi-model development and review loop, reviewed the exposition and results, and takes sole responsibility for all claims and any remaining errors.
- **Mathematical development, verification code, and exposition (OpenAI Astra 6.2 / `gpt-6.2-astra` via ChatGPT/Codex, Anthropic Claude Mythos 5.2 via `Claude Code`, and Google Gemini Carbon via Antigravity):** Developed the hash-isolation proof of Theorem 1, the signed-orbit finite certificates ($5 \le p \le 251$) and outward-rounded continuum interval certificates ($p \ge 251$) of Theorem 2 (`verifiers/fourth_completion/`), the quadratic-norm finitary transfer and rate comparison of Theorem 3, the faithful partition-rank deduction of Corollary 1, and the manuscript revisions.
- **Cross-model adversarial review:** Independent read-only review passes across model families (OpenAI Astra 6.2, Anthropic Claude Mythos 5.2, and Google Gemini Carbon) checked the proofs, certificate-to-theorem logical implications, and scope limits (including explicitly distinguishing the exact clean-projection subclasses from the open unrestricted optimum in $[\Gamma_{p,3}, p]$).

**Verification methodology.** Numerical computations for Theorems 2 and 3 are backed by dependency-free Python 3.9+ standard-library verifiers using exact `fractions.Fraction` arithmetic and outward-rounded `Decimal` interval bounds (Section 7). AI review passes are error-finding tools and are not a substitute for independent execution of the verifiers or human specialist peer review (which remains pending).

---

## References

1. Jonah Blasiak, Thomas Church, Henry Cohn, Joshua A. Grochow, Eric Naslund, William F. Sawin, and Chris Umans. *On cap sets and the group-theoretic approach to matrix multiplication*. [arXiv:1605.06702v4](https://arxiv.org/abs/1605.06702v4), January 14, 2017.
2. Jakob Führer and Vladislav Taranchuk. *Large line-free sets and their applications*. [arXiv:2403.18611v2](https://arxiv.org/abs/2403.18611v2), February 10, 2026.
3. Sankeerth Rao Karingula and Shachar Lovett. *Limitations of the slice rank method in additive combinatorics*. [arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044v1), September 22, 2026.
4. Robert Kleinberg, Will Sawin, and David E. Speyer. *The Growth Rate of Tri-Colored Sum-Free Sets*. [arXiv:1607.00047v3](https://arxiv.org/abs/1607.00047v3), July 6, 2018.
5. László Miklós Lovász and Lisa Sauermann. *A lower bound for the* $k$-*multicolored sum-free problem in* $\mathbb{Z}_m^n$. [arXiv:1804.08837v2](https://arxiv.org/abs/1804.08837v2), November 21, 2018.
6. Masato Mimura and Norihide Tokushige. *Avoiding a shape, and the slice rank method for a system of equations*. [arXiv:1909.10509v1](https://arxiv.org/abs/1909.10509v1), September 23, 2019.
7. Eric Naslund. *The Partition Rank of a Tensor and* $k$-*Right Corners in* $\mathbb{F}_q^n$. [arXiv:1701.04475v3](https://arxiv.org/abs/1701.04475v3), September 19, 2019.
8. Sergey Norin. *A distribution on triples with maximum entropy marginal*. *Forum of Mathematics, Sigma* **7** (2019), e46, December 9, 2019. [doi:10.1017/fms.2019.47](https://doi.org/10.1017/fms.2019.47).
9. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors*. OpenAI Math Release, November 24, 2026. [Release manuscript](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md).
10. Luke Pebody. *Proof of a Conjecture of Kleinberg-Sawin-Speyer*. [arXiv:1608.05740v3](https://arxiv.org/abs/1608.05740v3), July 5, 2018.
