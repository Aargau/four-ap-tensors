# Four-colored arithmetic progression matchings over finite fields

**Justin Bronder** · Independent researcher

Working draft v1.0 · December 4, 2026 · [bronder@corabo.com](mailto:bronder@corabo.com)

Justin Bronder directed the investigation. AI models developed the arguments, wrote the verification programs, and reviewed the draft. Human specialist review is pending.

[Download the typeset PDF](four-colored-progression-matchings.pdf?raw=true)

## Abstract

Let $M_p(n)$ count the largest induced matching in the four-partite hypergraph of four-term arithmetic progressions in $\mathbb F_p^n$. We prove that its exponential growth rate is at least the sharp three-colored sum-free rate $\Gamma_{p,3}$ at $p=5$ and $p=7$. In these constructions the first three columns already contain only the designated triples, so the bounds are sharp under that additional requirement. The unrestricted four-color optimum remains open. We control repeated fourth vertices by hashing the two endpoints of each candidate triple and estimating the entropy of its fourth coordinate. A second construction using quadratic norms gives the lower rate $\sqrt{p\Gamma_{p,4}}$ at every prime $p\ge5$. Its rate is smaller at five and seven. Each construction also yields a lower bound for the minimum partition rank over faithful weightings of the progression relation, over every coefficient field.

## 1. The matching problem and the fourth completion

Fix a prime $p\ge5$. A matching consists of ordered rows $(x_{i,0},x_{i,1},x_{i,2},x_{i,3})$ of four-term arithmetic progressions in $G=\mathbb F_p^n$. Each column is injective in $i$. Whenever $(x_{i_0,0},x_{i_1,1},x_{i_2,2},x_{i_3,3})$ is a progression, one has $i_0=i_1=i_2=i_3$. Constant rows are allowed. Write $M_p(n)$ for the maximum number of rows. Products and the bound $1\le M_p(n)\le p^n$ give $L_p=\lim_n M_p(n)^{1/n}=\sup_n M_p(n)^{1/n}$. For $k\ge3$, put

```math
\Gamma_{p,k}=\min_{0\lt t\le1}(1+t+\cdots+t^{p-1})t^{-(p-1)/k}.
```

Mimura and Tokushige call this a multicolored $T$-free set for the two-equation system $x_0-2x_1+x_2=x_1-2x_2+x_3=0$. For three colors, Blasiak et al. proved the upper bound $3\Gamma_{p,3}^n$. Kleinberg, Sawin and Speyer, with the optimal-marginal result proved independently by Pebody and Norin, attained the matching lower rate. Their construction isolates triples by type classes and progression-free hashes. A retained triple has a unique fourth completion, but different triples can have the same completion. Our first result gives a sufficient entropy condition to remove these repetitions. [Mimura–Tokushige, Definition 4.2](https://arxiv.org/pdf/1909.10509#page=13) · [Blasiak et al.](https://arxiv.org/abs/1605.06702) · [Kleinberg–Sawin–Speyer](https://arxiv.org/abs/1607.00047) · [Pebody](https://arxiv.org/abs/1608.05740) · [Norin, Theorem 2](https://doi.org/10.1017/fms.2019.47)

**Theorem 1 (fourth completions).** On the set $S_p$ of nonnegative integer triples with sum $p-1$, let $P$ be a rational law whose three marginals equal $\nu$. Suppose it maximizes joint entropy among all laws on $S_p$ with those marginals. Let $\eta$ be the image of $P$ under $D=(3(c+1)-a)/2\bmod p$. Then $`L_p\ge 2^{\min\{H(\nu),H(\eta)\}}`$. In particular, the construction preserves the full first-three rate whenever $H(\eta)\ge H(\nu)$. The resulting matchings have only the designated AP triples in their first three columns. Entropies are in bits.

Positive rational potentials give one convenient class of eligible laws. If $P(a,b,c)=\phi_a\phi_b\phi_c/Z$, the expectation of $\log_2 P$ is determined by the marginals. For every $Q$ with those marginals, $H(Q)=H(P)-D_{\rm KL}(Q\Vert P)$ with divergence in bits. In particular $P$ maximizes entropy against nonsymmetric competitors as required.

## 2. Proof of Theorem 1

Take $n$ a multiple of a denominator of $P$. Let $W$ be the words of type $\nu$, let $U$ contain all triples in $W^3$ with $a+b+c\equiv(p-1)\mathbf1\bmod p$, and let $V$ consist of triples of joint type $P$. Each coordinate sum in $U$ is at least $p-1$. Their sum is exactly $n(p-1)$ since the digit mean is $(p-1)/3$. Equality holds coordinate by coordinate as integers, on all of $U$. Encode the progression as $(a,-b/2,c+\mathbf1,D)$ in $\mathbb F_p^n$. The first-three equation is equivalent to the triple congruence, and $D$ is the unique continuation.

Write $h=H(P)$, $s=H(\nu)$ and $s_4=H(\eta)$. The multinomial formula bounds each fixed type class between its entropy exponential divided by a polynomial and the entropy exponential. Since $p$ is fixed, only polynomially many joint types occur. Thus $|V|\ge2^{nh}/\mathrm{poly}(n)$, $|U|\le\mathrm{poly}(n)2^{nh}$ and $|W|\ge2^{ns}/\mathrm{poly}(n)$. Coordinate permutations are transitive on a type class. Each of the first three vertices has degree $|U|/|W|$ in its leg. A candidate's fourth word has degree exactly $|V|/|\mathrm{type}(\eta)|$ in $V$, by the same transitivity and equivariance. Put $`s_* = \min(s,s_4)`$. At most $`\mathrm{poly}(n)2^{n(h-s_*)}`$ other edges per candidate require a collision test. First-three conflicts are counted in all of $U$, while fourth-coordinate conflicts are counted in $V$.

For fixed $\varepsilon>0$ take a prime $q>2(p-1)$ with $`\log_2 q=n(h-s_*+\varepsilon)+O(1)`$ by Bertrand's postulate. In $\mathbb F_q$ take a three-term-progression-free set $B$ of size $q^{1-o(1)}$. For example, use base $2K$ and take digits $0,\ldots,K-1$ on one squared-norm level with $d=\lfloor\sqrt{\log q}\rfloor$ and $K=\lfloor(q/4)^{1/d}/2\rfloor$. The encodings are below $q/4$, addition has no carries, and one level contains at least $K^d/(d(K-1)^2+1)$ points. Choose independent uniform $u,v\in\mathbb F_q$ and $\alpha\in\mathbb F_q^n$. Using integer digit representatives, hash the three columns by

$$
A=u+\alpha\cdot a,\quad C=v+\alpha\cdot c,\quad B'=(u+v+\alpha\cdot((p-1)\mathbf1-b))/2.
$$

Keep vertices with hashes in $B$. On every edge of $U$, $A+C=2B'$. A fixed edge survives with probability $|B|/q^2$ since $A=C\in B$ is necessary and sufficient.

For two distinct neighboring edges let $\ell=a-c$. If the integer differences $\ell,\ell'$ agree, then $\Delta a=\Delta c$. A shared $a$ or $c$ forces equality of both and hence of $b$. A shared $b$ gives $\Delta a+\Delta c=0$ over the integers, again equality. If fourth words agree, then $\Delta D=(3\Delta c-\Delta a)/2=\Delta a=0$ in $\mathbb F_p^n$. The digit representatives force integer equality of the words. Thus in every collision case $\ell-\ell'\ne0$ and remains nonzero modulo $q$, since its entries have magnitude at most $2(p-1)$. Joint survival requires $u-v+\alpha\cdot\ell=u-v+\alpha\cdot\ell'=0$. Their coefficient vectors are independent in $\mathbb F_q$, giving unconditional probability at most $q^{-2}$.

Delete a surviving candidate at any of its counted conflicts with another surviving edge. The ratio of the expected deletion bound to the expected candidate count is at most $`\mathrm{poly}(n)2^{n(h-s_*)}/|B|=2^{-n\varepsilon+o(n)}`$. Some hash leaves at least $`2^{n(s_*-\varepsilon)-o(n)}`$ rows. No two retained rows share any column vertex, since such a pair of surviving candidates would have triggered deletion. A mixed first-three AP assembled from retained vertices lies in $U$ and survives all three vertex hashes, regardless of its joint type. It shares its first vertex with a retained candidate, so the deletion rule forces it to equal that candidate's triple. The fourth word is then prescribed, and fourth-column injectivity fixes its row. Let $n$ tend to infinity for this law and then $\varepsilon$ decrease to zero. Zero padding covers gaps between denominator multiples. The isolation argument for the first three columns uses all of $U$, so those three columns contain only their prescribed AP triples.

## 3. Attaining the three-color benchmark at five and seven

**Theorem 2.** For $p=5,7$, the construction of Theorem 1 attains exponential rate $\Gamma_{p,3}$. The two bases are approximately $4.461577766$ and $6.156205$, respectively.

### Five digits

At five let the four permutation-orbit masses in the order $400,310,220,211$ be $`A,B,C,D_*`$. For a common marginal $\nu$ they obey $A=3\nu_4$, $B=3\nu_3$, $C=3\nu_0-2A-B$ and $`D_*=1-A-B-C`$. Symmetrizing any joint law with the three specified marginals preserves its marginals and increases or preserves entropy. The identified symmetric law therefore maximizes entropy, so Theorem 1 applies whenever its masses are rational and its fourth marginal has the required entropy. Since $a+b+c=4$, the fourth digit is $3a+b$ modulo five.

Put $Z(t)=\sum_{i=0}^4t^i$. Let $\theta$ be the unique positive root of $8t^4+5t^3+2t^2-t-4=0$. This is the critical-point equation $3tZ'(t)=4Z(t)$. The polynomial has one sign change and opposite signs at $0.704$ and $0.705$. Since $Z(t)t^{-4/3}$ diverges at zero and at infinity, this critical point gives its global minimum. The digit law $\nu_i=\theta^i/Z(\theta)$ has mean $4/3$, and

$$
2^{H(\nu)}=Z(\theta)\theta^{-4/3}=\Gamma_{5,3}.
$$

Form the four orbit masses above. Bounding $\nu_i$ between $.704^i/Z(.705)$ and $.705^i/Z(.704)$ gives $.356<\nu_0<.359$, $.123<\nu_3<.126$ and $.087<\nu_4<.089$. Hence $.261<A<.267$, $.369<B<.378$, $.156<C<.186$, and $`D_*>0`$. These masses give the specified entries of $\nu$ at $0,3,4$. Normalization and mean $4/3$ determine the other two entries.

The following counts enumerate $3a+b\bmod5$ across the distinct ordered permutations of each orbit.

| Orbit | Number of triples | Counts at fourth digits $0,1,2,3,4$ |
| --- | ---: | --- |
| $400$ | 3 | $1,0,1,0,1$ |
| $310$ | 6 | $1,2,0,2,1$ |
| $220$ | 3 | $0,1,1,1,0$ |
| $211$ | 3 | $1,0,1,0,1$ |

Thus $\eta_0=\eta_4=(1-C)/3-B/6$, $\eta_1=\eta_3=(B+C)/3$, and $\eta_2=(1-B)/3$. The bounds on $B,C$ give $\max_i\eta_i<.22$. Also $\Gamma_{5,3}\le Z(.7)(.7)^{-4/3}<9/2$, which can be checked by cubing. Therefore

$$
2^{H(\eta)}\ \ge\ (\max_i\eta_i)^{-1}>50/11>9/2>2^{H(\nu)}.
$$

This strict inequality persists for rational symmetric orbit masses approaching $`(A,B,C,D_*)`$. Apply Theorem 1 separately to each rational law and use continuity of entropy. Since the same limiting matching rate is at least $2^{H(\nu)}$ for every rational approximant, it is also at least their limit $\Gamma_{5,3}$.

As a rational example, orbit masses $(1/4,3/8,3/16,3/16)$ give $\nu=(17,12,9,6,4)/48$ and $\eta=(10,9,10,9,10)/48$. Theorem 1 then gives the lower base $2^{H(\nu)}=4.4596511721\ldots$.

### Seven digits

Put $Z(t)=\sum_{j=0}^6 t^j$. Choose $\theta$ solving
$\sum_{j=0}^6(j-2)\theta^j=0$. The mean $tZ'(t)/Z(t)$ increases strictly
from 0 to 3 on $(0,1]$, since its derivative with respect to $\log t$
is the variance of the digit. Thus $\theta$ uniquely minimizes $Z(t)/t^2$.
The law $v_j=\theta^j/Z(\theta)$ has mean 2 and satisfies
$2^{H(v)}=Z(\theta)/\theta^2$.

As reference use the product law $P_0$ with potential
$(100,99,85,71,63,66,100)$. In the order
$(006,015,024,114,033,123,222)$, its seven permutation-orbit masses are

$$
m^0=(3000000,3920400,3213000,1852389,1512300,3584790,614125)/17697004.
$$

Let $d_j=v_j-\nu^0_j$, where $\nu^0$ is the common marginal of $P_0$.
Define $Q$ by distributing the following adjusted masses uniformly within
each orbit. The second column gives twice the increment to $m^0$.

| Orbit | Twice the mass increment |
|---|---|
| 006 | $6d_6$ |
| 015 | $6d_5$ |
| 024 | $-3d_1+6d_4+3d_5$ |
| 114 | $3d_1-3d_5$ |
| 033 | $3d_3$ |
| 123 | $0$ |
| 222 | $-3d_3-6d_4-6d_5-6d_6$ |

The increments sum to zero. The contribution of an orbit to a digit marginal
is its mass times the multiplicity of that digit divided by 3. This gives
exactly the desired corrections at digits $1,3,4,5,6$. Digits 0 and 2
then follow from total mass 1 and mean 2. Hence all three marginals of $Q$
are exactly $v$.

Two rational inequalities complete the estimate. Every adjusted orbit mass is
greater than $3/100$, and

$$
\chi^2(Q,P_0)
=\sum_{i=1}^7\frac{(m_i-m_i^0)^2}{m_i^0}
<\frac1{50000}.
$$

For a reproducible enclosure, use $\ell=767806779692/10^{12}$ and
$u=767806779693/10^{12}$. Substitution in the defining polynomial gives
opposite signs, so $v_j$ lies between $\ell^j/Z(u)$ and $u^j/Z(\ell)$.
Substitution of these rational intervals into the table proves both bounds.
The [standard-library checker](../scripts/check_four_ap_seven_optimizer.py)
performs these comparisons and verifies the marginal inverse. Every pass
condition uses integer or rational arithmetic.

### Controlling the entropy-maximizing joint law

Let $`P_*`$ maximize joint entropy on $S_7$ among *all* laws with each
marginal $v$. Existence follows from compactness and the feasible law $Q$.
Strict concavity gives uniqueness, so $`P_*`$ is invariant under coordinate
permutations. It is positive on every triple, as moving a small distance
toward the strictly feasible $Q$ would otherwise increase entropy by an
order $t\log(1/t)$ term at the zero entries against an $O(t)$ change on
the positive entries.

Because $\log P_0$ is a constant plus a sum of three single-digit
functions, its expectation is fixed over this feasible set. Thus $`P_*`$
minimizes $D_{\rm KL}(P\Vert P_0)$ there. Measuring this divergence in
natural logarithms, Pinsker's inequality and $\log x\le x-1$ give

```math
2\,\mathrm{TV}(P_*,P_0)^2
\le D_{\rm KL}(P_*\Vert P_0)
\le D_{\rm KL}(Q\Vert P_0)
\le \chi^2(Q,P_0)<1/50000.
```

In particular $`\mathrm{TV}(P_*,P_0)<1/300`$, with TV denoting half the
$\ell^1$ distance.

The reference marginal numerators in increasing digit order, with common
denominator $17697004$, are

$$
\begin{aligned}
\nu^0 &: (4881900,3736656,2880055,2203130,1688463,1306800,1000000),\\
\eta^0 &: (2735688,2310463,2848330,2321865,2321865,2848330,2310463).
\end{aligned}
$$

Write $s_k(\mu)$ for the sum of the largest $k$ coordinates. Enumeration
gives $\min_{1\le k\le6}(s_k(\nu^0)-s_k(\eta^0))=1310463/17697004>7/100$.
Each $s_k$ is 1-Lipschitz in TV because it is the largest probability of
a $k$-element subset. Each of the two images contracts TV. Thus, for
$`\eta_* = D_\#P_*`$, every proper prefix difference
$`s_k(v)-s_k(\eta_*)`$ exceeds $7/100-2/300>0$.
Strict Schur concavity of entropy gives $`H(\eta_*)>H(v)`$.

### Returning to rational product laws

Positivity of $`P_*`$ allows differentiation along the kernel of the
three-marginal map. The objective gradient is orthogonal to that kernel, so
$`\log P_*(a,b,c)`$ is a sum of three single-digit functions and a constant.
Permutation symmetry lets us average this equality over all six permutations.
Exponentiation yields $`P_*(a,b,c)\propto\phi_a\phi_b\phi_c`$ for one
strictly positive real potential $\phi$.

Approximate its seven entries by positive rationals. The normalized product
laws and their two marginals converge to $`P_*,v,\eta_*`$, respectively.
The strict entropy inequality persists for all sufficiently close
approximants by continuity. Each such *fixed rational* law gives
$L_7\ge2^{H(\nu)}$ by Theorem 1. Passing to the
limit in these lower bounds gives $L_7\ge2^{H(v)}=\Gamma_{7,3}$.

## 4. Further rational checkpoints

For the following two integer potentials, summing the triple weights gives strict majorization of $\eta$ by $\nu$. Rational logarithm enclosures give the stated strict bounds for the resulting rates and entropy differences. Normalizing all entries of a potential by a common factor leaves its law unchanged.

| $p$ | Potential, in digit order | Lower bound on $2^{H(\nu)}$ | Lower bound on $H(\eta)-H(\nu)$ in bits |
|---|---|---:|---:|
| 11 | 100,106,96,82,69,58,50,46,47,56,100 | 9.533596877 | 0.199906533 |
| 13 | 100,109,101,87,74,62,53,46,42,40,42,53,100 | 11.219814720 | 0.205804468 |

For each rational law, Theorem 1 applies at its own marginal. Computing the rate at a fitted potential alone gives no equality with the geometric-marginal objective. The [arithmetic checker](../scripts/check_four_ap_product_laws.py) computes the integer histograms, checks descending partial sums, bounds logarithms above and below, and compares the rates with the norm construction.

## 5. A norm construction for every prime

**Theorem 3.** For each fixed prime $p\ge5$,

```math
M_p(m)\ \ge\ (\sqrt{p\Gamma_{p,4}})^m\exp(-O_p(\sqrt m)).
```

More explicitly, if $q=p^h$ and a four-colored sum-free family of size $s$ is available in the additive group of $\mathbb F_q$, then

```math
M_p(2h)\ \ge\ \frac{(q-1)^2(q+1)}{6q^2}\,s .
```

The finite inequality is a transfer from any such family. Its proof requires no hypothesis about how the input family was constructed.

### Prescribe the four norm values

Lovász and Sauermann give a family in $(\mathbb Z/p\mathbb Z)^h$ of size $s\ge\Gamma_{p,4}^{h-O_p(\sqrt h)}$. For an input with rows $(y_{i,0},\ldots,y_{i,3})$, the equation $\sum_{j=0}^3y_{i_j,j}=0$ holds exactly when all four row indices agree. Each column is injective, since a repeated entry could be substituted into an existing solution. Use an additive isomorphism with $\mathbb F_q$. Divide the four columns by $1,-3,3,-1$, respectively. Now the only solutions to $u_0-3u_1+3u_2-u_3=0$ are the original rows. Each row is the evaluation at $0,1,2,3$ of a unique polynomial $\alpha+\beta j+\gamma j^2$. The coefficients $3$ and $2$ are invertible under the prime assumption. [Lovász and Sauermann, Theorem 1.3, p. 2](https://arxiv.org/pdf/1804.08837#page=2)

Add the evaluations of the **same** uniformly random quadratic with three independent uniform coefficients to all rows. This translates each column bijectively, preserves the single equation, and makes the coefficient triple of each individual row uniform in $\mathbb F_q^3$. Keep the rows with $\alpha\ne0$ and nonsquare discriminant $\Delta=\beta^2-4\alpha\gamma$. Here nonsquare excludes zero. For fixed $\alpha\ne0$ and $\beta$, $\Delta$ is uniform as $\gamma$ varies. Thus each row survives with probability $(q-1)^2/(2q^2)$. Linearity of expectation gives one shift retaining at least this fraction.

### Lift one row, and eliminate the conjugate solutions

Set $E=\mathbb F_{q^2}$. Write $\bar z=z^q$, $\mathrm{Tr}(z)=z+\bar z$, and $N(z)=z\bar z$. For each retained row, choose either root $z$ of

```math
Z^2-(\beta/\alpha)Z+\gamma/\alpha=0.
```

Its discriminant is $\Delta/\alpha^2$, so the two roots are distinct elements $z,\bar z\in E\setminus\mathbb F_q$. For every $x$ in the shell $N(x)=\alpha$ the row $(x(1+jz))_{j=0}^3$ is an arithmetic progression, and its four norms are $\alpha+\beta j+\gamma j^2$. The shell has $q+1$ points since $N:E^\times\to\mathbb F_q^\times$ is surjective with kernel of order $q+1$. Each $1+jz$ is nonzero, so every column within this orientation is injective.

Conversely, for a progression $x+jd$ with those norms one has $N(x)=\alpha\ne0$. Comparing coefficients of $N(x+jd)=\alpha[1+j\mathrm{Tr}(d/x)+j^2N(d/x)]$ shows that $d/x$ must be $z$ or $\bar z$. This uses equality of two polynomials of degree at most two at three distinct points. These are exactly the two possible orientations.

Let $v=(1+\bar z)/(1+z)$. It has norm one and $v\ne1$. On the shell join $x$ to $vx$ by an undirected edge. This graph has maximum degree two. A greedy independent set $I$ has size at least $(q+1)/3$, since choosing a vertex deletes at most three vertices. Use just the rows $(x(1+jz))_{j=0}^3$ with $x\in I$. A conjugate-orientation edge starting at $x\in I$ would have second entry $x(1+\bar z)=(vx)(1+z)$, forcing $vx\in I$. The independent-set choice excludes it.

### The union is an induced matching

Take any progression across the four selected columns. Its norms satisfy the single finite-difference equation because the norm of an affine-linear function of $j$ is quadratic. The base family forces all four norms to come from the same row index. Distinct base rows have disjoint norm shells in each fixed column. The preceding orientation argument therefore applies within that one row, forces the chosen orientation, and determines the whole progression from its first vertex. This proves both injectivity and the absence of extra progressions after taking the union.

Multiplying the retained number of base rows by $(q+1)/3$ gives the finite inequality. Substituting the Lovász–Sauermann bound proves the claimed asymptotic formula as a lower bound, first for $m=2h$. Appending a zero coordinate to all four columns handles odd dimensions, absorbing a constant depending on $p$.

## 6. Clean projections and partition rank

If three specified columns contain only their designated solutions, they give a tri-colored sum-free family. Indeed the entries at $0\le i<j<k\le3$ must satisfy $(k-j)x_i-(k-i)x_j+(j-i)x_k=0$, whose three coefficients are nonzero modulo $p$. Rescaling the columns gives the sum-free equation. Applying the Blasiak et al. bound to Cartesian powers of an $r$-row family gives $r^t\le3\Gamma_{p,3}^{nt}$, and hence $r\le\Gamma_{p,3}^n$. With Theorems 1–2 this proves exactness for the subclass with clean first-three projection at five and seven. At five the affine maps $t\mapsto4+u(t-4)$, $u\in\mathbb F_5^\times$, preserve the four positions as a set and act transitively on them. They transfer this exactness to each specified projection. A four-color family beating $\Gamma_{p,3}^n$ must contain a mixed triple in every projection. Each such triple's completion lies outside its omitted column.

For a coefficient field $K$, let $F_K(n)$ minimize partition rank over tensors supported *exactly* on the four-term progression relation, and let $D_K(n)$ minimize it when only pairwise distinct inputs are prescribed. The four vertex sets of any matching restrict each faithful tensor to a diagonal with as many nonzero entries as there are rows. Such a diagonal has partition rank equal to its size. Restriction cannot increase partition rank. Appending the distinct tags $0,1,2,3$ in a new coordinate to the respective columns restricts a distinct-input realization to a full realization in one lower dimension. Thus

```math
 D_K(n)\le F_K(n)\le D_K(n+1),\qquad
 M_p(n)\le F_K(n)\le p^n.
```

The two minima have equal respective lower and upper exponential growth rates. Each lower growth rate is at least $L_p$. Karingula and Lovett proved full slice rank for faithful weightings and asked for the minimum partition-rank rate. These inequalities give explicit lower bounds for their question. The unrestricted matching rate and the partition-rank minimum are still undetermined by this argument. [Naslund, Lemma 11](https://arxiv.org/pdf/1701.04475#page=6) · [Karingula–Lovett, §§1.3 and 3.4](https://arxiv.org/html/2609.27044v1#S1.SS3)

The distinction between matches on actual points and diagonal tensors obtained by linear restriction grew out of our investigation of OpenAI’s geometric cost for sharing information among tensor sites. That work inspired the question studied here. [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026)](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md)

## Reproducing the arithmetic

The following scripts run from the repository root with Python 3. The prime-five, prime-seven and rational-law checks use exact fractions for every asserted inequality. The norm script also enumerates small examples. The estimates in Theorems 1 and 3 follow from their proofs for all powers.

~~~console
python scripts/check_four_ap_five_optimizer.py
python scripts/check_four_ap_seven_optimizer.py
python scripts/check_four_ap_product_laws.py
python scripts/check_four_ap_norm.py
~~~

For the general realization of the extremizing three-color marginal see Norin and Lovász–Sauermann. Here the fourth marginal must also satisfy an entropy inequality. For comparison, Führer–Taranchuk's one-set construction gives base $5^{5/6}$ at five, by using constant rows. Extension-field norms along affine lines also occur in that construction. [Norin, Theorem 2](https://doi.org/10.1017/fms.2019.47) · [Lovász–Sauermann, Theorems 1.3–1.4](https://arxiv.org/pdf/1804.08837#page=2) · [Führer–Taranchuk, Corollary 6.1](https://arxiv.org/pdf/2403.18611#page=14)

## References

1. Jonah Blasiak, Thomas Church, Henry Cohn, Joshua A. Grochow, Eric Naslund, William F. Sawin, and Chris Umans. *On cap sets and the group-theoretic approach to matrix multiplication*. [arXiv:1605.06702v4](https://arxiv.org/abs/1605.06702v4), January 14, 2017.
2. Jakob Führer and Vladislav Taranchuk. *Large line-free sets and their applications*. [arXiv:2403.18611v2](https://arxiv.org/abs/2403.18611v2), February 10, 2026.
3. Sankeerth Rao Karingula and Shachar Lovett. *Limitations of the slice rank method in additive combinatorics*. [arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044v1), September 22, 2026.
4. Robert Kleinberg, Will Sawin, and David E. Speyer. *The Growth Rate of Tri-Colored Sum-Free Sets*. [arXiv:1607.00047v3](https://arxiv.org/abs/1607.00047v3), July 6, 2018.
5. László Miklós Lovász and Lisa Sauermann. *A lower bound for the* $`k`$-*multicolored sum-free problem in* $`\mathbb{Z}_m^n`$. [arXiv:1804.08837v2](https://arxiv.org/abs/1804.08837v2), November 21, 2018.
6. Masato Mimura and Norihide Tokushige. *Avoiding a shape, and the slice rank method for a system of equations*. [arXiv:1909.10509v1](https://arxiv.org/abs/1909.10509v1), September 23, 2019.
7. Eric Naslund. *The Partition Rank of a Tensor and* $`k`$-*Right Corners in* $`\mathbb{F}_{q}^{n}`$. [arXiv:1701.04475v3](https://arxiv.org/abs/1701.04475v3), September 19, 2019.
8. Sergey Norin. *A distribution on triples with maximum entropy marginal*. *Forum of Mathematics, Sigma* **7** (2019), e46, December 9, 2019. [doi:10.1017/fms.2019.47](https://doi.org/10.1017/fms.2019.47).
9. OpenAI. *Euclidean geometry in the asymptotic spectrum of tensors*. OpenAI Math Release, November 24, 2026. [Release manuscript](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md).
10. Luke Pebody. *Proof of a Conjecture of Kleinberg-Sawin-Speyer*. [arXiv:1608.05740v3](https://arxiv.org/abs/1608.05740v3), July 5, 2018.
