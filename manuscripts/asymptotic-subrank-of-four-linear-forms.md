# Asymptotic subrank of tensors supported on four linear forms

**Justin Bronder** · Independent researcher

Working draft v1.0 · December 4, 2026 · [bronder@corabo.com](mailto:bronder@corabo.com)

Justin Bronder directed the investigation. AI models developed the arguments, wrote the verification programs, and reviewed the draft. Human specialist review is pending.

[Download the typeset PDF](asymptotic-subrank-of-four-linear-forms.pdf?raw=true)

## Abstract

Let four pairwise independent linear forms on $\mathbb F_p^2$ label the legs of a tensor, with unit coefficient at every point of their joint image. Over every coefficient field of characteristic $p$ its asymptotic subrank is $p$ for all sufficiently large primes, uniformly in the forms. The proof gives no explicit prime threshold. For the four arithmetic-progression forms the same result holds at every prime from 5 through 101 by exact finite certificates. In these regimes the standard progression indicator on $\mathbb F_p^m$ has partition rank $p^{m-o(m)}$. A Vandermonde basis change exposes a tight slice of minimal total degree. We estimate the missing coefficients on that slice, construct an exactly uniform-marginal law on the remaining support, and apply the higher-order Coppersmith–Winograd bound.

## The theorem and its context

**Theorem 1.** There is an absolute $p_0$ such that for every prime $p\ge p_0$, every field $K$ of characteristic $p$, and every four linear forms $L_1,\ldots,L_4$ on $\mathbb F_p^2$ with any two linearly independent, the tensor

```math
 T_L=\sum_{a,d\in\mathbb F_p} e_{L_1(a,d)}\otimes e_{L_2(a,d)}
          \otimes e_{L_3(a,d)}\otimes e_{L_4(a,d)}
 \quad\text{in } (K^p)^{\otimes4}
```

has asymptotic subrank $\widetilde Q_K(T_L)=p$. For $L_j(a,d)=a+(j-1)d$, the same equality holds for each prime $5\le p\le101$.

Here $Q_K(T)$ is the largest $s$ for which independent linear maps on the four legs send $T$ to $\sum_{i=1}^s e_i^{\otimes4}$, and $\widetilde Q_K(T)=\lim_{m\to\infty}Q_K(T^{\otimes m})^{1/m}$, with the limit given by supermultiplicativity. The prime and coefficient field are fixed in that limit. Our analytic estimates use $p\to\infty$ to exhibit a usable support at each sufficiently large prime. The proof gives no numerical cutoff, and the finite computation concerns only the AP forms.

**Corollary 1 (partition rank of the indicator).** In every case covered by the theorem,

```math
  \lim_{m\to\infty}\mathrm{prank}_K(T_L^{\otimes m})^{1/m}=p.
```

Indeed a tensor of subrank $s$ restricts linearly to a diagonal tensor of partition rank $s$. Applying linear maps on the legs preserves the partition in each product term, so partition rank is monotone under this restriction. Consequently $Q_K(T_L^{\otimes m})\le\mathrm{prank}_K(T_L^{\otimes m})\le p^m$, the last inequality by expansion in the first leg. Taking roots proves the claim. For progression forms the power is exactly the standard 0/1 indicator on $\mathbb F_p^m$. Minimizing partition rank over all nonzero weights on the same support is a separate question. The proof leaves unclassified any AP prime above 101 that falls below the unspecified analytic cutoff. [Naslund, Lemma 11](https://arxiv.org/pdf/1701.04475#page=6) · [Karingula–Lovett, §1.3](https://arxiv.org/html/2609.27044v1#S1.SS3)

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

The null space $K_p$ of $G$ consists exactly of $f_j(t)=b_j+\lambda u_t$, with common $\lambda$ and $\sum b_j=0$. Indeed $\sum f_j(t_j)=0$ at every point of $S$. Compare two points with entries $(t+1,z)$ and $(t,z+1)$ in any two chosen legs. For any $0\le t,z<n$, the remaining two entries can be chosen with sum $2n-1-t-z$. Hence every forward difference is equal. The affine form and its constant constraint follow. The continuum null space on continuous vectors is the corresponding affine space $K$. The squared slice identity $\langle f,\mathcal G f\rangle=\int(\sum f_j(u_j))^2$ first gives the slice equation pointwise by continuity. On translating the coordinates to $[0,1]$, compare $(x+h,y)$ with $(x,y+h)$, for $0<h\le1,\ x,y\in[0,1-h]$. The remaining coordinates can always sum to $2-h-x-y$. All increments of the same length agree, and continuity gives the common affine slope.

There are $M<\infty$ and $p_1$ such that $`\|f\|_\infty\le M\|Gf\|_\infty`$ on $K_p^\perp$ for $p\ge p_1$. Otherwise choose increasing $p$ and sup-unit $f_p\perp K_p$ with $Gf_p\to0$ in sup norm. The off-diagonal part of $Gf_p$ has bounded, equi-Lipschitz piecewise linear interpolants, since each kernel entry changes by at most $1/p^2$ per grid step. Each component of $f_p$ is uniformly approximated by minus that off-diagonal contribution divided by $D_p$, and $D_p$ tends uniformly to a continuous strictly positive function. By compactness a subsequence of the interpolants of $f_p$ converges uniformly to a sup-unit $f$. Riemann sums give $\mathcal Gf=0$ and $f\perp K$. This contradiction proves the uniform estimate.

Lemma 1 gives $`\|G'-G\|_{\infty\to\infty}=O(p^{-1/3})`$, since each missing point containing a given leg-digit deletes at most four units from the corresponding row of $AA^\mathsf T$. Both matrices annihilate $K_p$ and preserve its orthogonal complement. The previous lower bound therefore gives invertibility of $G'$ on $K_p^\perp$ for all sufficiently large $p$, with inverse norm at most $2M$.

Let $g_p$ sample $g$ on each grid. The vector $\mathbf1-G'g_p$ tends uniformly to zero by the kernel formula, uniform Riemann sums, and the perturbation estimate. It belongs to $K_p^\perp$ since $\mathbf1\perp K_p$. Solve $G'\delta=\mathbf1-G'g_p$ there. Then $`\|\delta\|_\infty=o(1)`$. The weights

$$
 P_p=p^{-3}A'^\mathsf T(g_p+\delta)
$$

are positive for large $p$ and have marginals $A'P_p=p^{-1}\mathbf1$ exactly. If $c=\sum_{\Phi} P_p(x)^2$, the Gram identity gives $p^3c=p^{-1}\sum_{j,t}(g_p+\delta)_{j,t}\to4\int_I g=C$. The uniform bounds on the removed points make this convergence uniform in the choice of forms.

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

The limits of the two left-hand sides are $C/4$ and $C^3/4$, both strictly below one. For comparison in Shannon units, $3\log_2p-h\le\log_2(p^3c)$. Thus the limiting deficit is bounded above in the limsup sense by $\log_2(16552/10491)<2/3$. The certified separation from $2/3$ exceeds $0.0088$ bits. The marginal repair costs $o(1)$ in this bound, since its exact Gram identity gives $p^3c\to C$ uniformly. This establishes existence of a cutoff without assigning it a numerical value. For each collision rank the entropy penalty in the theorem is at most $h-\log_2 p$. The lower bound for the induced matching rate on $\Phi$ is therefore $p$, which also bounds the rate above by any one vertex class.

To lift a matching on $\Phi^{\times m}$, group its matched edges by their four total leg degrees across the $m$ copies. Keep the largest class, losing a factor of at most $(mn+1)^4$. Every mixed word formed using its four vertex sets has total degree $2mn$. If its coefficient in the full transformed tensor is nonzero, each copy must have degree at least $2n$, and hence exactly $2n$. Such a word lies in $\Phi^{\times m}$ and so is a matched edge. Coordinate deletions followed by nonzero diagonal scalings thus give a unit tensor in matching characteristic. Taking $m$-th roots proves the claimed lower bound; a one-leg flattening gives the upper bound $p$.

## 5. Four distinct directions over the field of three elements

Over $\mathbb F_3$ there are exactly four projective directions of linear forms in two variables. For four pairwise independent forms the degree-four slice has 19 digit tuples. The center $(1,1,1,1)$ vanishes since at every input one of the four forms is zero. Every other tuple is a permutation of $(2,2,0,0)$ or $(2,1,1,0)$. For the first type take the two contributing forms as coordinates. For the second take the two exponent-one forms as $X,Y$; the remaining contributing form is $uX+vY$ with $uv\ne0$. The $X^2Y^2$ coefficient is $2uv\ne0$. Thus the true slice consists of the 18 noncentral tuples.

Under the uniform law on this support each digit occurs six times per leg. For each fixed leg pair the sum of squared fiber sizes is $R=45-(3^2-2^2)=40$; deleting the center reduces just the fiber above $(1,1)$. With $c=1/18$, the two rank-one tests in §4 are $3\cdot2^2c=2/3$ and $3R^2c^3=200/243$. The same degree lift gives $\widetilde Q_K(T_L)=3$ in characteristic three. The four AP forms at this prime repeat their first leg in the fourth position, so this conclusion concerns the four distinct projective directions.

## 6. Exact certificates for the progression forms

At a given prime, the two inequalities at the end of §4 suffice when $R_0$ is replaced by the largest number $R$ of ordered support pairs which agree in two specified legs. This is the maximum, over the six leg pairs, of the sum of the squared fiber sizes. Using the actual support here gives a stronger certificate than counting on the complete degree slice.

The following algorithm is deterministic. It constructs the actual support by the recurrence of §1. In coordinates $x=a$, $y=a+d$, the remaining forms are $2(y-x/2)$ and $3(y-2x/3)$, giving the parameters in the code. Assign an unnormalized rational weight $\sum_j u_{i_j}$ to a surviving point $i$. For each leg, we form the integer matrix sending $u$ to that leg's vector of marginal sums. Solving their summed equations proposes a common potential. The verifier checks each original marginal equation separately, every point weight for nonnegativity and both rank-one inequalities exactly. Consequently neither the symmetry ansatz nor a nonsingularity assumption is required to *certify* the output. Positive probability on every support point is unnecessary in §4.

For example, at $p=5$ the actual support has size 79, $R=281$, and the integer potential $(94,61,30,14,0)$ gives common marginal sum 2496. Dividing the point weights by $5\cdot2496$ gives $c=199/15600$. Both $5\cdot281^2c^3$ and $5\cdot 9c$ are strictly below one. The same comparisons succeed at all 24 primes from 5 through 101. A numerical value printed by the checker is a display of a checked rational inequality.

### Reproduction

The [standalone checker](../scripts/check_prime_range.py) uses Python 3 and SymPy. From the repository root, run the following command. Without arguments it covers all 24 primes from 5 to 101. To check just one, append its value.

~~~console
python scripts/check_prime_range.py
~~~

## References

1. Srinivasan Arunachalam, Péter Vrana, and Jeroen Zuiddam. *The asymptotic induced matching number of hypergraphs: balanced binary strings*. [arXiv:1905.03148v1](https://arxiv.org/abs/1905.03148v1), May 8, 2019.
2. Matthias Christandl, Omar Fawzi, Hoang Ta, and Jeroen Zuiddam. *Larger Corner-Free Sets from Combinatorial Degenerations*. [arXiv:2111.08262v1](https://arxiv.org/abs/2111.08262v1), November 16, 2021.
3. Matthias Christandl, Péter Vrana, and Jeroen Zuiddam. *Asymptotic tensor rank of graph tensors: beyond matrix multiplication*. [arXiv:1609.07476v2](https://arxiv.org/abs/1609.07476v2), September 10, 2019.
4. Sankeerth Rao Karingula and Shachar Lovett. *Limitations of the slice rank method in additive combinatorics*. [arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044v1), September 22, 2026.
5. Eric Naslund. *The Partition Rank of a Tensor and* $`k`$-*Right Corners in* $`\mathbb{F}_{q}^{n}`$. [arXiv:1701.04475v3](https://arxiv.org/abs/1701.04475v3), September 19, 2019.
6. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors*. OpenAI Math Release, November 24, 2026. [Release manuscript](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md).
7. Zahra Raissi, Christian Gogolin, Arnau Riera, and Antonio Acín. *Constructing optimal quantum error correcting codes from absolute maximally entangled states*. [arXiv:1701.03359v2](https://arxiv.org/abs/1701.03359v2), April 28, 2017.
