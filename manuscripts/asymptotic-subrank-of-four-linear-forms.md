# Asymptotic subrank of tensors supported on four linear forms

**Justin Bronder** · Independent researcher

Working draft v1.2 · December 6, 2026 · [bronder@corabo.com](mailto:bronder@corabo.com)

Justin Bronder directed the investigation. AI models developed the arguments, wrote the verification programs, formalized the $p=5$ case in Lean 4, and reviewed the draft (details in §7). Human specialist review is pending.

[Download the typeset PDF](asymptotic-subrank-of-four-linear-forms.pdf?raw=true)

## Abstract

For every prime $p\ge5$, the unit-coefficient tensor on the four-term arithmetic progressions in $\mathbb F_p$ has asymptotic subrank $p$ over every field of characteristic $p$. Its indicator on $\mathbb F_p^m$ consequently has partition rank $p^{m-o(m)}$. For four arbitrary pairwise independent linear forms on $\mathbb F_p^2$, the same conclusions hold at every prime $p\ge42{,}500$. A Vandermonde change exposes a tight minimal-degree slice. A discrete spectral gap gives an explicit uniform-marginal repair bound on that slice. For progression forms, estimates on gaps between zero coefficients and on the entropy of swap collisions bridge the analytic and exact finite ranges.

| Headline Result | Scope | Verification Status |
| :--- | :--- | :--- |
| $\widetilde Q_K(T_{4\text{-AP}})=5$ ($\mathrm{char}\,K=5$) | Prime $p=5$, unit 4-AP tensor (Thm 1) | `lean-compiled` (unconditional; `AVZTheorem3General` & `AVZTheorem3PhiFive` formalized in Lean 4, `0 sorry`, standard axioms; [`lean/FourAP/SubrankFive/`](../lean/FourAP/SubrankFive/)) |
| $\mathrm{prank}_K(T_{4\text{-AP}}^{\otimes m})=5^{m-o(m)}$ ($\mathrm{char}\,K=5$) | Prime $p=5$, unit 4-AP indicator (Cor 1) | `model-audited` paper deduction from the $p=5$ Lean subrank theorem via Naslund Lemma 11 (*not in Lean*) |
| $\widetilde Q_K(T_{4\text{-AP}})=p$ and $\mathrm{prank}_K(T_{4\text{-AP}}^{\otimes m})=p^{m-o(m)}$ ($\mathrm{char}\,K=p$) | Every prime $p\ge7$, unit 4-AP tensor (Thm 1, Cor 1) | `model-audited` proof; `verifier-audited` finite ($5\le p\le2003$) and swap-entropy ($p\ge2000$) certificates ([`verifiers/subrank/`](../verifiers/subrank/); *not in Lean*) |
| $\widetilde Q_K(T_L)=p$ and $\mathrm{prank}_K(T_L^{\otimes m})=p^{m-o(m)}$ ($\mathrm{char}\,K=p$) | Every prime $p\ge42{,}500$, arbitrary 4 pairwise independent forms on $\mathbb F_p^2$ (Thm 1, Cor 1) | `model-audited` proof; `verifier-audited` collision and 6-digit Gibbs bounds ([`verifiers/subrank/`](../verifiers/subrank/); *not in Lean*) |

*Note: Only the $p=5$ progression case (`FourAP.four_ap_asymp_subrank_five`) is formalized in Lean 4; the single-copy Lean modules (`C01`, `C02`, `C04b`) in [`lean/FourAP/`](../lean/FourAP/) do not machine-check the $p\ge7$ or $p\ge42{,}500$ claims above.*

## The theorem and its context

**Theorem 1.** For every prime $p\ge42{,}500$, every field $K$ of characteristic $p$, and every four linear forms $L_1,\ldots,L_4$ on $\mathbb F_p^2$ with any two linearly independent, the tensor

```math
 T_L=\sum_{a,d\in\mathbb F_p} e_{L_1(a,d)}\otimes e_{L_2(a,d)}
          \otimes e_{L_3(a,d)}\otimes e_{L_4(a,d)}
 \quad\text{in } (K^p)^{\otimes4}
```

has asymptotic subrank $\widetilde Q_K(T_L)=p$. For $L_j(a,d)=a+(j-1)d$, the same equality holds for every prime $p\ge5$.

Here $Q_K(T)$ is the largest $s$ for which independent linear maps on the four legs send $T$ to $\sum_{i=1}^s e_i^{\otimes4}$, and $\widetilde Q_K(T)=\lim_{m\to\infty}Q_K(T^{\otimes m})^{1/m}$, with the limit given by supermultiplicativity. The prime and coefficient field are fixed in that limit. The AP proof uses exact finite certificates for $5\le p\le2003$ and a uniform entropy estimate for $p\ge2000$. The cutoff $42{,}500$ applies to all choices of four pairwise independent forms. [AP entropy estimate](progression-swap-entropy.md) · [Uniform cutoff](uniform-subrank-cutoff.md)

**Corollary 1 (partition rank of the indicator).** In every case covered by the theorem,

```math
  \lim_{m\to\infty}\mathrm{prank}_K(T_L^{\otimes m})^{1/m}=p.
```

Indeed a tensor of subrank $s$ restricts linearly to a diagonal tensor of partition rank $s$. Applying linear maps on the legs preserves the partition in each product term, so partition rank is monotone under this restriction. Consequently $Q_K(T_L^{\otimes m})\le\mathrm{prank}_K(T_L^{\otimes m})\le p^m$, the last inequality by expansion in the first leg. Taking roots proves the claim. For progression forms the power is exactly the standard 0/1 indicator on $\mathbb F_p^m$. Minimizing partition rank over all nonzero weights on the same support is a separate question. [Naslund, Lemma 11](https://arxiv.org/pdf/1701.04475#page=6) · [Karingula–Lovett, §1.3](https://arxiv.org/html/2609.27044v1#S1.SS3)

The joint image of the four forms is a linear code of dimension two in which any two coordinates determine the codeword. A uniform codeword has pairwise independent coordinates. For real single-coordinate labels the variance of their sum equals the sum of their variances. A constant sum therefore forces each label to be constant. Thus the original support does not admit injective integer labels of constant sum. The higher-order Coppersmith–Winograd theorem instead enters after a basis change available over $K$. The induced matching it produces gives subrank for the unweighted tensor under linear maps. A coordinatewise matching among the original APs, or a bound for the minimum over faithful weightings, requires other arguments. [Christandl–Vrana–Zuiddam, Theorem 1.2.4](https://arxiv.org/abs/1609.07476) · [Arunachalam–Vrana–Zuiddam, Theorem 1.3](https://arxiv.org/html/1905.03148) · [Karingula–Lovett, §1.3](https://arxiv.org/html/2609.27044v1#S1.SS3)

The same four-coordinate codes occur as supports of absolutely maximally entangled states over the complex numbers. That interpretation concerns reduced states of the code superposition. The coefficient calculation below uses the vanishing of power sums in characteristic $p$. For a related use of changes of support to obtain combinatorial bounds, see the construction of corner-free sets by Christandl, Fawzi, Ta and Zuiddam. [Raissi–Gogolin–Riera–Acín](https://arxiv.org/abs/1701.03359) · [Christandl–Fawzi–Ta–Zuiddam](https://arxiv.org/abs/2111.08262)

For a four-partite support, an induced matching is a collection of edges with distinct vertices in each leg such that the four selected vertex sets span exactly those edges. Its asymptotic size is the limiting $m$-th root of the largest induced matching in the coordinatewise $m$-fold product. Entropies below are in bits.

Our question about the progression tensor grew out of an attempt to apply OpenAI’s geometric cost for information shared among tensor sites to the four positions of a progression. This motivated the question of how much diagonal information linear restrictions can extract. [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026)](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md)

## 1. A discrete slice and its missing coefficients

Write $n=p-1$. The change of basis with entries $x^i$, for $x\in\mathbb F_p$ and $0\le i\le n$, is invertible by Vandermonde. The transformed entries are moments $M(i)=\sum_{a,d}\prod_jL_j(a,d)^{i_j}$, with $x^0=1$. A monomial survives summing over two independent coordinates only when both exponents are positive multiples of $n$. In particular $M(i)=0$ when $\sum i_j<2n$. Let $`S=\{i\in\{0,\ldots,n\}^4:\sum i_j=2n\}`$ and $`\Phi=\{i\in S:M(i)\ne0\}`$. We first work entirely on $\Phi$.

**Lemma 1.** For every leg and every fixed digit $c$, at most $O(p^{5/3})$ entries of $S$ with that digit are missing from $\Phi$.

Fix the exponent $c$ and choose a second exponent $e$. Take the other two forms as coordinates $X,Y$. After nonzero scalar rescalings the first two forms are $X+AY,X+BY$, with $A,B\ne0$ and $A\ne B$. Put $s=c+e$ and

```math
 f_k=[z^k](1+Az)^c(1+Bz)^e .
```

If the exponent of $Y$ in the other two legs is $n-k$, their exponent of $X$ is $n-s+k$. On the slice only $X^nY^n$ survives, so this entry vanishes exactly when $f_k=0\bmod p$. The allowed $k$ range from $l=\max(0,s-n)$ to $h=\min(n,s)$. If $l=0$, then $f_l=1$. Otherwise write $1+Az=(1+Bz)+(A-B)z$. At $k=l$ all terms of index $i<l$ contain $\binom{n+l-i}{l-i}=0\bmod p$, and $l\le c$. Hence $f_l=\binom{c}{l}(A-B)^l\ne0$.

Logarithmic differentiation, or direct multiplication after clearing the two linear denominators, gives

$$
 (k+1)f_{k+1}=[Ac+Be-(A+B)k]f_k+AB(s-k+1)f_{k-1}.
$$

When $s\ge p$, the backward coefficient $AB(s-k+1)$ vanishes at $k=s-n=l$ and nowhere else in the admissible band. At $s=n$ it likewise vanishes at $l=0$. For $l<k<h$, the coefficient of $f_{k-1}$ is nonzero since $1\le s-k+1\le n$. This recurrence and $f_l\ne0$ exclude adjacent zeros, including at the right endpoint. If $f_k=f_{k+t}=0$, $k+t\le h$, then $t\ge2$ and $f_{k+1}\ne0$. Iterating expresses
$\big[\prod_{j=2}^{t}(k+j)\big] f_{k+t}/f_{k+1}$
as a polynomial in $e$ of degree $t-1$ with leading coefficient $B^{t-1}$, at parameter values having $f_k=0$. Indeed, start the formal recurrence at values $0,1$. Clearing denominators, the first term raises degree by one; the second multiplies the polynomial two steps back by a quantity at most linear in $e$. None of the cleared factors vanish. Thus at fixed $c,k,t$ at most $t-1$ possible digits $e$ realize the pair.

More explicitly, put $L_j(E)=Ac+BE-(A+B)j$ and let $P_0=1$, $P_1=L_{k+1}(E)$. For $v\ge2$ the cleared recurrence is

```math
P_v=L_{k+v}(E)P_{v-1}+(k+v)AB(c+E-k-v+1)P_{v-2}.
```

At the two zero positions $P_{t-1}(e)=0$. Its leading coefficient in the indeterminate $E$ is $B^{t-1}$ and $t-1<p$. The candidate roots $e=0,\ldots,p-1$ are distinct residues.

Count consecutive gaps in the zero list for each $e$. Gaps of length at most $b$ contribute at most $p\sum_{t=2}^b(t-1)$ across all $e$. Gaps longer than $b$ contribute at most $p^2/b$, since they are disjoint within each row. Add at most $p$ for the last zero of each row. Take $b=\lfloor p^{1/3}\rfloor$. This proves the lemma with an absolute constant.

## 2. A positive continuum density with uniform marginals

Use coordinates $u_i\in I=[-1/2,1/2]$ with $\sum u_i=0$, and measure $du_1du_2du_3$, eliminating $u_4$. Eliminating any other coordinate gives the same measure. Fixing two coordinates $u,v$ leaves fiber length $1-|u+v|$. Integration in $v$ gives the one-coordinate fiber area $D(u)=3/4-u^2$.

Seek a density $w(u)=\sum_i g(u_i)$ for one smooth even function $g$. Changing $v$ to $-v$ in each off-diagonal integral uses the evenness of $g$. Its one-coordinate marginal is

```math
 D(u)g(u)+3\int_I (1-|u-v|)g(v)\,dv.
```

Let $F(0)=1,\ F'(0)=0,\ (3-t^2)F''(t)=6F(t)$, and $d=F(1)+F'(1)$. Set $D(u)g(u)=F(2u)/d$. This function has second derivative $6g(u)$. The integral in the last display has second derivative $-2g(u)$ in the interior of $I$, so the marginal is affine and, by evenness, constant. Integrating $(Dg)''=6g$ gives $\int_I g=2F'(1)/(3d)$. At $u=1/2$ the marginal equals $F(1)/d+(3/2)\int_I g=1$. Consequently $w$ integrates to one and

$$
 C:=\int w^2=4\int_I g=\frac{8F'(1)}{3(F(1)+F'(1))}.
$$

For an exact bound, write $F(t)=\sum_{j\ge0} c_jt^{2j}$. The first five coefficients are $1,1,2/9,2/45,1/105$, and

$$
 \frac{c_{j+1}}{c_j}=\frac{(2j)(2j-1)+6}{3(2j+1)(2j+2)}\le\frac13\quad(j\ge1).
$$

This gives a convergent positive series on a neighborhood of $[-1,1]$. In particular $g$ has a positive minimum. We have $F(1)\ge34/15$ and $F'(1)\le142/45+9/70$, since the derivative tail from $j=4$ is at most $\frac1{105}\sum_{k\ge0}(8+2k)3^{-k}=9/70$. Substitution yields

$$
 C\le\frac{16552}{10491}<\frac{79}{50}<4^{1/3}.
$$

## 3. Repairing the marginals on the true finite support

Let $A$ be the incidence matrix with $4p$ rows, $|S|$ columns, and a one for each leg and digit of a slice point. Set $G=p^{-2}AA^\mathsf T$; use $A',G'$ for $\Phi$. Each leg carries the grid $u_t=t/n-1/2$ for $0\le t\le n$. Orthogonality of potential vectors uses the usual dot product divided by $p$. The diagonal block of $G$ is multiplication by
$D_p(t)=p^{-2}\sum_{z=0}^{n}(p-|t+z-n|)$.
The cross-block matrix entries are $(p-|t+z-n|)/p^2$. Thus $D_p(t)\to D(u_t)$ uniformly. The limiting operator $\mathcal G$ on four continuous functions has diagonal $D$ and off-diagonal integral kernel $1-|u+v|$.

The null space $K_p$ of $G$ consists exactly of $f_j(t)=b_j+\lambda u_t$, with common $\lambda$ and $\sum b_j=0$. Indeed $\sum f_j(t_j)=0$ at every point of $S$. Compare two points with entries $(t+1,z)$ and $(t,z+1)$ in any two chosen legs. For any $0\le t,z<n$, the remaining two entries can be chosen with sum $2n-1-t-z$. Hence every forward difference is equal. The affine form and its constant constraint follow.

Write $\|f\|_2^2=p^{-1}\sum_{j,t}f_j(t)^2$. We first give bounds valid on the full slice at every odd prime. We then quantify the cost of removing its zero coefficients. For the latter estimates set $P_0=5{,}000{,}000$ and $B=224$.

**A discrete spectral gap.** Fold the scalar grid by $x=|u|$, let $\nu$ denote the resulting probability, and write $\alpha=n/p$. The off-diagonal block integrates $1-\alpha|u+v|$ against the original uniform empirical law. On even functions it becomes the kernel $B_e(x,y)=1-\alpha\max(x,y)$ against $\nu$, and on odd functions it becomes $-B_o(x,y)=-\alpha\min(x,y)$. Both unsigned kernels are positive semidefinite. They are positive multiples of kernels of the form $\min(a(x),a(y))=\int_0^\infty {\bf1}_{s\le a(x)}{\bf1}_{s\le a(y)}\,ds$ on nonnegative inputs.

Decompose the leg index into the common component and its pointwise sum-zero complement. The even common and odd sum-zero blocks of $G$ are $D_p+3B_e$ and $D_p+B_o$, each bounded below by $d_0=(p+1)/(2p)$. The even sum-zero block $D_p-B_e$ has the constant ground state since $D_p(x)=\int B_e(x,y)\,d\nu(y)$. Orthogonality to the constant null vectors makes each of its scalar leg components mean zero. Its quadratic form is $\frac12\iint B_e(x,y)(f(x)-f(y))^2\,d\nu(x)d\nu(y)$. Since $B_e\ge d_0$, it too has gap at least $d_0$ on this complement.

The common odd block $D_p-3B_o$ has ground state $x$ because the original common leg potential $u$ sums to zero on $S$. An odd function vanishes at the atom $x=0$. For $f\perp x$, its quadratic form is
$$
 \frac12\iint 3 B_o(x,y)xy
 \left(\frac{f(x)}x-\frac{f(y)}y\right)^2\,d\nu(x)d\nu(y)
 \ \ge\ 6\alpha\,\mathbb E_\nu[x^2]\,\|f\|_{L^2(\nu)}^2
 = d_0\|f\|_{L^2(\nu)}^2 .
$$
The quotient can be set to zero at $0$. The inequality uses $\min(x,y)\ge2xy$ on $[0,1/2]$, expansion of the squared difference, and $\int xf=0$. Here $\mathbb E_\nu x^2=(p+1)/(12(p-1))$. These four blocks prove $G|_{K_p^\perp}\ge d_0 I$.

The same gap gives an explicit inverse estimate in the sup norm. Write $b=Gf$ for $f\perp K_p$ and $k_t(z)=1-|t+z-n|/p$. With $\mathbb E_p$ denoting the uniform digit average, expanding the square gives

$$
 \mathbb E_p k_t^2=D_p(t)-(1-p^{-2})/6,\qquad
 3\mathbb E_p k_t^2\le 4D_p(t)^2 .
$$

For the inequality, $4D^2-3D+(1-p^{-2})/2$ is increasing for $D\ge d_0$, and equals $(p+1)/(2p^2)$ at $d_0$. Cauchy–Schwarz in the three off-diagonal terms of row $(j,t)$ gives $D_p(t)|f_j(t)|\le\|b\|_\infty+2D_p(t)\|f\|_2$. The spectral gap gives $\|f\|_2\le d_0^{-1}\|b\|_2\le2d_0^{-1}\|b\|_\infty$. In particular, for every odd prime,

$$
 \boxed{\ \|(G|_{K_p^\perp})^{-1}\|_{\infty\to\infty}
         \le 5/d_0=\frac{10p}{p+1}<10.\ }
$$

**Counting missing entries.** For fixed leg and digit $c$, let $\epsilon_c$ be its number of missing entries divided by $p^2$. In the proof of Lemma 1, a gap $t$ between consecutive zeros has $t\ge2$. There are at most $p(t-1)$ such gaps of length $t$ across all rows with fixed $c$, by the polynomial root count at each possible starting index. Their lengths sum to at most $\sum_e(h-l)=p^2D_p(c)-p$, since a row has $h-l+1$ entries. Count at most one extra zero per row and use $1\le t/B+(1-t/B)_+$ on every gap. This gives
$$
 \epsilon_c\le\frac1p+\frac{D_p(c)-1/p}{B}
            +\frac{(B-1)(B-2)}{6p}.
$$
Indeed, $\sum_{t=2}^{B-1}(1-t/B)(t-1)=(B-1)(B-2)/6$. Direct summation gives $D_p(u)=D(u)+[(2p-1)u^2+1/4]/p^2$, with maximum $3/4+1/(4p^2)$ and minimum $(p+1)/(2p)$. Thus every $\epsilon_c$ is bounded by
$$
 \epsilon=P_0^{-1}+3/(4B)+(B-1)(B-2)/(6P_0)<0.004999.
$$

The deletion matrix $G-G'$ is positive semidefinite and its maximum sum of absolute row entries is at most $4\epsilon$. Symmetry gives the same bound on its spectral norm. The matrix $G'$ therefore has gap at least $\lambda=1/2-4\epsilon>0.48$ on $K_p^\perp$, and its diagonal entries are at least $1/2-\epsilon$.

**Sampling the continuum potential.** Its power series in $u^2$ has nonnegative coefficients, so $g$ is even and convex. Differentiating $g(u)=F(2u)/(D(u)d)$ at the right endpoint gives $g'(1/2)=4$. Consequently $g$ is 4-Lipschitz. Direct rational bounds from the series give
$$
 \min g>0.2405,\qquad \max g<0.823,\qquad C<1.5700,\qquad
 \mathbb E_p[g^2]<0.18 .
$$
Here $\mathbb E_p$ denotes the empirical grid mean. For reproducibility, keep $c_0,\ldots,c_{16}$ from the recurrence in §2. The tails in $F(1)$ and $F'(1)$ are bounded by $c_{16}/2$ and $(16+3/2)c_{16}$. Use the lower bound for $F(1)$ and the upper bound for $F'(1)$ in $8F'(1)/(3(F(1)+F'(1)))$. Bound $\int g^2$ by the right-endpoint sum on 512 equal intervals of $[0,1/2]$, with doubling by evenness. The empirical expectation differs by at most $8\max g\,W$, where $W=(2p-1)/(6p(p-1))$. This $W$ is the mean absolute displacement when uniform $[0,1]$ points in $[j/p,(j+1)/p]$ are sent to $j/(p-1)$.

Write $g_p$ for the same function sampled on all four legs. For fixed $u$, replacing $h(u,v)=1-|u+v|$ by $h_p=1-\alpha|u+v|$ changes its empirical integral against $g$ by at most $\max g/(2p)$, because $\mathbb E_p|u+v|\le1/2$ by convexity in $u$ and symmetry of $v$. The Lipschitz constant of $hg$ in $v$ is at most $4+\max g$. The diagonal sampling error is at most $\max g/(2p)$ by the exact $D_p$ formula. Hence
$$
 \|\mathbf1-Gg_p\|_\infty
 \le 2\max g/p+3(4+\max g)W<7/p,\qquad
 \langle\mathbf1,g_p\rangle_p\le C+16W<C+6/p .
$$
Each removed point contributes at most $4\max g$ times its normalized row count. Thus $r=\mathbf1-G'g_p$ satisfies $\|r\|_\infty\le r_*:=7/P_0+4\epsilon\max g$. Both $g_p$ and $r$ lie in $K_p^\perp$, by evenness and leg symmetry for $g_p$, and the fact that $G'$ kills $K_p$ for $r$. Let $\delta=(G'|_{K_p^\perp})^{-1}r$. Then $\|\delta\|_2\le2r_*/\lambda$.

For one leg-digit row, the cross-block functional on the other three legs has norm at most
$$
 k_*=\sqrt{3(7/12+5/(12p^2))}<1.324 .
$$
Indeed, its entries are bounded by those of the complete-slice off-diagonal block. The empirical squared row norm for a single other leg is $p^{-1}\sum_z(1-|t+z-n|/p)^2$. The window of length $p$ of a symmetric unimodal sequence is largest when centered; summation there gives $7/12+5/(12p^2)$. The individual row equations consequently give
$$
 \|\delta\|_\infty\le
 \frac{(1+2k_*/\lambda)r_*}{1/2-\epsilon}<0.217<\min g.
$$
The law $P=p^{-3}A'^{\mathsf T}(g_p+\delta)$ is therefore strictly positive and has all four marginals exactly uniform.

**Collision and rank-one tests.** Put $c=\sum P^2$. Completing the square gives
$$
 p^3c=2\langle\mathbf1,g_p\rangle_p-\langle g_p,G'g_p\rangle_p
   +\langle r,(G'|_{K_p^\perp})^{-1}r\rangle_p.
$$
The deleted quadratic energy is $p^{-3}\sum_{z\in S\setminus\Phi}(\sum_i g_p(z_i))^2\le16\epsilon\,\mathbb E_p[g^2]$, by Cauchy-Schwarz at each point followed by the missing row bound for each of the four legs. On the full support, $2\langle\mathbf1,g_p\rangle_p-\langle g_p,Gg_p\rangle_p\le C+(6+28\max g)/p<C+30/p$. Combining the bounds,
$$
 p^3c\le C+30/P_0+16\epsilon\mathbb E_p[g^2]+4r_*^2/\lambda
 <1.586659.
$$
For $L=(p+1)/2$ and $R_0=(p^4+p^2)/2$, the two rank-one expressions are respectively $(p^3c)(1+p^{-1})^2/4<0.397$ and $(p^3c)^3(1+p^{-2})^2/4<0.9986$. The rank-two and degree-lift arguments in §4 now apply. The [exact tail checker](../verifiers/subrank/tail.py) checks all numerical enclosures with rational arithmetic at $P_0$, using bounds monotone in $1/p$.

For the limiting statement, choose $B=\lfloor p^{1/3}\rfloor$ in the missing-entry estimate. Then $\epsilon\to0$, $\|r\|_\infty\to0$ and the row equations give $\|\delta\|_\infty\to0$, uniformly over the forms. The exact identity $p^3c=\langle\mathbf1,g_p+\delta\rangle_p$ gives $p^3c\to C$.

**Uniform marginals at every admissible prime.** Feasibility itself holds for every choice of four pairwise independent forms and every prime at which they exist. Flatten the original tensor across $12\mid34$. Each pair of coordinates parametrizes the code bijectively, so the $p^2$ by $p^2$ flattening is a permutation matrix. The four Vandermonde changes preserve invertibility. Order transformed rows by their digit sum $s$, and columns by $2n$ minus their digit sum. Entries above the block diagonal vanish by §1. Each diagonal block is square of size $p-|s-n|$ and hence is invertible. A nonzero determinant term selects a matching in the true support in each block. Uniform mass $1/p^2$ on each of the selected tuples gives independent uniform digits on legs 1 and 2, and also on legs 3 and 4. This proves exact feasibility. The §4 swap test additionally needs a quantitative entropy bound.

## 4. Induced matchings and linear subrank

The tight-hypergraph theorem of Christandl, Vrana and Zuiddam, stated directly for induced matchings by Arunachalam, Vrana and Zuiddam, applies to $\Phi$ with integer labels given by its four digits, shifting the last label by $-2n$. Let $h$ be the maximum Shannon entropy on $\Phi$ with all four marginals uniform. The feasible law of §3 gives $h\ge-\log_2 c$ by the collision-entropy bound. Apply the theorem to a law attaining $h$. The collision relations $R\subseteq\Phi^2$ contain at least one off-diagonal pair, and all pairs in each $R$ share one fixed leg. Write $r(R)$ for the rational rank of its difference vectors and let $Q$ range over joint laws on $R$ with all eight coordinate marginals uniform. The logarithm of the asymptotic induced matching number is bounded below by $h-2\max_{R,Q}\bigl[(H(Q)-h)/r(R)\bigr]$. [Arunachalam, Vrana and Zuiddam, Theorem 1.3](https://arxiv.org/html/1905.03148) · [Christandl, Vrana and Zuiddam, Theorem 1.2.4](https://arxiv.org/abs/1609.07476)

Every difference has coordinate sum zero and a common zero coordinate, so $r$ is one or two. If $r=2$, the shared uniform coordinate implies $H(Q)\le 2h-\log_2 p$ by conditional subadditivity. If $r=1$, take a primitive integer generator $\nu$ of its rational line. When $`\|\nu\|_\infty\ge2`$, each fiber along this direction has at most $L=(p+1)/2$ lattice points in the digit cube. Hence $H(Q)\le h+\log_2 L$. Otherwise $\nu=\pm(e_i-e_j)$ for distinct $i,j$. A pair in the relation then has its other two digits fixed. The full slice has at most

$$
 R_0=2\sum_{t=1}^{p-1}t^3+p^3=(p^4+p^2)/2
$$

ordered pairs for this choice of fixed legs. Indeed, at each fixed-pair sum the number of choices for the fixed pair and for each of the two free pairs is the same triangular fiber size. Thus $H(Q)\le\log_2 R_0$. Both rank-one bounds give $2H(Q)\le3h-\log_2 p$ as soon as

$$
 pL^2c\le1,\qquad pR_0^2c^3\le1.
$$

The limits of the two left-hand sides are $C/4$ and $C^3/4$, both strictly below one. For comparison in Shannon units, $3\log_2p-h\le\log_2(p^3c)$. Thus the limiting deficit is bounded above in the limsup sense by $\log_2(16552/10491)<2/3$. The certified separation from $2/3$ exceeds $0.0088$ bits. The marginal repair costs $o(1)$ in this bound, since its exact Gram identity gives $p^3c\to C$ uniformly. Section 3 bounds both tests explicitly for every $p\ge5{,}000{,}000$. For each collision rank the entropy penalty in the theorem is at most $h-\log_2 p$. The lower bound for the induced matching rate on $\Phi$ is therefore $p$, which also bounds the rate above by any one vertex class.

For arbitrary four directions, the [uniform-cutoff argument](uniform-subrank-cutoff.md) sharpens the swap bound using its six uniform digit marginals and proves $2H(Q)\le3h-\log_2 p$ for $p\ge42{,}500$. For the progression forms the [AP swap proof](progression-swap-entropy.md) establishes this inequality for every rank-one direction at primes $p\ge2000$. It uses the missing coefficients in both the entropy lower bound and the collision upper bound. The numerical margin for ordinary swaps is greater than $0.01210$ nats in $h-(2H(Q)+\ln p)/3$ when all entropies are measured in nats. Section 6 supplies the overlapping finite range.

To lift a matching on $\Phi^{\times m}$, group its matched edges by their four total leg degrees across the $m$ copies. Keep the largest class, losing a factor of at most $(mn+1)^4$. Every mixed word formed using its four vertex sets has total degree $2mn$. If its coefficient in the full transformed tensor is nonzero, each copy must have degree at least $2n$, and hence exactly $2n$. Such a word lies in $\Phi^{\times m}$ and so is a matched edge. Coordinate deletions followed by nonzero diagonal scalings thus give a unit tensor in matching characteristic. Taking $m$-th roots proves the claimed lower bound; a one-leg flattening gives the upper bound $p$.

## 5. Four distinct directions over the field of three elements

Over $\mathbb F_3$ there are exactly four projective directions of linear forms in two variables. For four pairwise independent forms the degree-four slice has 19 digit tuples. The center $(1,1,1,1)$ vanishes since at every input one of the four forms is zero. Every other tuple is a permutation of $(2,2,0,0)$ or $(2,1,1,0)$. For the first type take the two contributing forms as coordinates. For the second take the two exponent-one forms as $X,Y$; the remaining contributing form is $uX+vY$ with $uv\ne0$. The $X^2Y^2$ coefficient is $2uv\ne0$. Thus the true slice consists of the 18 noncentral tuples.

Under the uniform law on this support each digit occurs six times per leg. For each fixed leg pair the sum of squared fiber sizes is $R=45-(3^2-2^2)=40$; deleting the center reduces just the fiber above $(1,1)$. With $c=1/18$, the two rank-one tests in §4 are $3\cdot2^2c=2/3$ and $3R^2c^3=200/243$. The same degree lift gives $\widetilde Q_K(T_L)=3$ in characteristic three. The four AP forms at this prime repeat their first leg in the fourth position, so this conclusion concerns the four distinct projective directions.

## 6. Exact certificates for the progression forms

At a given prime, the two inequalities at the end of §4 suffice when $R_0$ is replaced by the largest number $R$ of ordered support pairs which agree in two specified legs. This is the maximum, over the six leg pairs, of the sum of the squared fiber sizes. Using the actual support here gives a stronger certificate than counting on the complete degree slice.

The following algorithm is deterministic. It constructs the actual support by the recurrence of §1. In coordinates $x=a$, $y=a+d$, the remaining forms are $2(y-x/2)$ and $3(y-2x/3)$, giving the parameters in the code. Assign an unnormalized rational weight $\sum_j u_{i_j}$ to a surviving point $i$. For each leg, we form the integer matrix sending $u$ to that leg's vector of marginal sums. Solving their summed equations proposes a common potential. The verifier checks each original marginal equation separately, every point weight for nonnegativity and both rank-one inequalities exactly. Consequently neither the symmetry ansatz nor a nonsingularity assumption is required to *certify* the output. Positive probability on every support point is unnecessary in §4.

For example, at $p=5$ the actual support has size 79, $R=281$, and the integer potential $(94,61,30,14,0)$ gives common marginal sum 2496. Dividing the point weights by $5\cdot2496$ gives $c=199/15600$. Both $5\cdot281^2c^3$ and $5\cdot 9c$ are strictly below one. The same comparisons succeed at all 24 primes from 5 through 101. A numerical value printed by the checker is a display of a checked rational inequality.

**Residual certificates on the finite interval.** The §3 gap also certifies a trial potential without an exact linear solve. Given a prime, enumerate all missing AP coefficients in the admissible band of §1. Rescaling $z$ gives the coefficients of $(1+3z/4)^c(1+z)^e$ in $\mathbb F_p$. Starting at $e=0$ and multiplying by $1+z$ gives a Pascal update for all $k<p$. Terms of larger degree cannot affect later coefficients below $p$. The verifier places each residue in a separate integer lane. A guard bit above $2p$ allows a conditional subtraction of $p$ in each lane after the update. Only zero lanes inside the admissible band count as deletions.

Let $\epsilon$ be the largest observed deleted row count divided by $p^2$, $\lambda=d_0-4\epsilon$, and $v$ any rational trial. Compute $r=\mathbf1-G'v$ exactly. If $\lambda>0$, write $\delta=(G'|_{K_p^\perp})^{-1}r$. The row-square identity in §3 also bounds a deleted cross-block row, since its entries only decrease. Thus
$$
 |\delta_j(t)|\le \frac{1+4D_p(t)/\lambda}{D_p(t)-\epsilon}\,\|r\|_\infty
 \le \frac{1+4d_0/\lambda}{d_0-\epsilon}\,\|r\|_\infty .
$$
The last quotient decreases with $D_p(t)$. A strict lower bound $\min v-\|\delta\|_\infty>0$ certifies a positive law. Completing the square gives the upper bound
$$
 p^3c\le\langle v,\mathbf1+r\rangle_p+\|r\|_2^2/\lambda .
$$
The finite verifier first tests both §4 inequalities with $R_0$. When necessary it computes $R$ from the actual holes. It rounds the continuum sample to propose $v$ and can refine it in rational arithmetic. All acceptance tests use integers or exact fractions after the proposal. They passed for all 302 primes $5\le p\le 2003$.

### Reproduction

From the repository root, run the standard-library verifiers with assertions enabled (and optionally the standalone Lean 4 build for the unconditional $p = 5$ proof):

~~~console
python verifiers/subrank/tail.py
python verifiers/subrank/moderate.py
python verifiers/subrank/mixture.py
python verifiers/subrank/ap_swap_excess.py
python verifiers/subrank/finite.py 5 2003 --jobs 4
lake -d lean build FourAP Verify
~~~

The [original exact-solve checker for primes through 101](../scripts/check_prime_range.py) is also preserved in `scripts/`.

## 7. AI Contributions and Workflow

To provide a transparent account of how this work was developed, we document the roles of the human author and the AI systems used across mathematical development, Lean 4 formalization, certificate verification, auditing, and writing:

- **Human direction and responsibility (Justin Bronder):** Formulated the research direction and problem framing, established the verification and epistemic-reporting standards (requiring exact rational / outward-rounded interval certificates, standalone Lean 4 kernel verification for $p = 5$ without `sorry` or `native_decide`, and strict separation between Lean-compiled and paper/verifier-audited ranges), orchestrated the multi-model workflow, reviewed the manuscripts, and takes sole responsibility for all claims and any remaining errors.
- **Mathematical development, verifiers, and Lean 4 formalization (OpenAI Astra 6.2 / `gpt-6.2-astra` via ChatGPT/Codex, Anthropic Claude Mythos 5.2 via `Claude Code`, and Google Gemini Carbon via Antigravity):** Developed the Vandermonde minimal-degree slice analysis, discrete spectral gap, swap-entropy and 6-digit Gibbs cutoffs, pure-stdlib Python finite and interval verifiers (`verifiers/subrank/`), and the standalone Lean 4 formalization of `AVZTheorem3General` ($\forall k \ge 2$) and the unconditional $p = 5$ headline theorem `FourAP.four_ap_asymp_subrank_five` (`lean/FourAP/SubrankFive/`).
- **Independent blind adversarial auditing:** Isolated read-only blind audits across **OpenAI Astra 6.2 (`gpt-6.2-astra`)** and **Anthropic Claude Mythos 5.2** verified definition preservation, proof soundness, kernel replay, and status-table consistency for the Lean 4 formalization and Python certificates.

**Verification methodology.** At $p = 5$, $\widetilde{Q}_K(T_{4\text{-AP}}) = 5$ is unconditionally machine-checked by the Lean 4 kernel (`v4.36.0`, Mathlib `fc4f59e5`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`). For $p \ge 7$ (AP forms) and $p \ge 42{,}500$ (general four forms), quantitative bounds rest on dependency-free Python 3.9+ exact rational and outward-rounded interval verifiers (`verifiers/subrank/`). AI review passes serve as an error-finding mechanism and are not a substitute for formal kernel verification or human specialist peer review (which remains pending).

## References

1. Srinivasan Arunachalam, Péter Vrana, and Jeroen Zuiddam. *The asymptotic induced matching number of hypergraphs: balanced binary strings*. [arXiv:1905.03148v1](https://arxiv.org/abs/1905.03148v1), May 8, 2019.
2. Matthias Christandl, Omar Fawzi, Hoang Ta, and Jeroen Zuiddam. *Larger Corner-Free Sets from Combinatorial Degenerations*. [arXiv:2111.08262v1](https://arxiv.org/abs/2111.08262v1), November 16, 2021.
3. Matthias Christandl, Péter Vrana, and Jeroen Zuiddam. *Asymptotic tensor rank of graph tensors: beyond matrix multiplication*. [arXiv:1609.07476v2](https://arxiv.org/abs/1609.07476v2), September 10, 2019.
4. Sankeerth Rao Karingula and Shachar Lovett. *Limitations of the slice rank method in additive combinatorics*. [arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044v1), September 22, 2026.
5. Eric Naslund. *The Partition Rank of a Tensor and* $`k`$-*Right Corners in* $`\mathbb{F}_{q}^{n}`$. [arXiv:1701.04475v3](https://arxiv.org/abs/1701.04475v3), September 19, 2019.
6. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors*. OpenAI Math Release, November 24, 2026. [Release manuscript](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md).
7. Zahra Raissi, Christian Gogolin, Arnau Riera, and Antonio Acín. *Constructing optimal quantum error correcting codes from absolute maximally entangled states*. [arXiv:1701.03359v2](https://arxiv.org/abs/1701.03359v2), April 28, 2017.
