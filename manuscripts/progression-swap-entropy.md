# Swap collisions for the four progression forms

**Proposition.** For the four arithmetic-progression forms over $\mathbb F_p$ and every prime $p\ge2000$, let $h$ denote the maximum entropy, in nats, of a distribution with uniform marginals on the nonzero minimal-degree support $\Phi$. For any rank-one collision relation and any of its admissible laws $Q$, one has $2H(Q)\le 3h-\ln p$.

For an ordinary swap, the proof gives $h-(2H(Q)+\ln p)/3>0.01210$ nats. The finite certificate interval in §6 of the [main manuscript](asymptotic-subrank-of-four-linear-forms.md) reaches 2003. Together with its rank-two and degree-lifting arguments, this proves full asymptotic subrank for every AP prime $p\ge5$.

## Zeros in one row of the progression coefficient matrix

Let $p\ge11$ be prime and $n=p-1$. Partition the four standard progression forms into two pairs, fix the exponents $c,e$ of the first pair, and let the exponents of the other pair vary on the slice of degree $2n$. Put $s=c+e$, $l=\max(0,s-n)$, $h=\min(s,n)$, and $\ell=h-l+1$. If $z$ entries of this row vanish, then for every integer $2\le T\le p$,

$$
z\ \le\ \left\lfloor 1+\frac{\ell-1}{T}+\frac{(T-1)(T-2)}6\right\rfloor .
$$

The same bound holds in columns. In particular $z=O(\ell^{2/3})$, by choosing $T$ close to $(3\ell)^{1/3}$. For $\ell=1$ the row is nonzero. The elementary bound $z\le\lfloor\ell/2\rfloor$ also follows from nonadjacency.

**Coefficient recurrence.** Use the two forms in the varying pair as coordinates $X,Y$. Rescale individual forms so the fixed pair is $X+AY,X+BY$ with $A,B$ distinct and nonzero. The varying exponents of $X,Y$ are respectively $n-s+k,n-k$ for $l\le k\le h$. On total degree $2n$ only $X^nY^n$ contributes to the sum over the field, so the nonzero pattern is that of
$$f_k=[u^k](1+Au)^c(1+Bu)^e.$$
Put $C=Ac+Be$ and $S=A+B$. Differentiating the generating polynomial gives, in $\mathbb F_p$,
$$
(k+1)f_{k+1}=(C-Sk)f_k+AB(s-k+1)f_{k-1}.
\tag{1}
$$
The initial coefficient $f_l$ is nonzero. If $l=0$ this is $f_0=1$. For $l>0$, expand $(1+Au)^c=((1+Bu)+(A-B)u)^c$. For each $0\le i<l$, the resulting coefficient contains $\binom{n+l-i}{l-i}=0$ in $\mathbb F_p$, while the $i=l$ term is $\binom cl(A-B)^l\ne0$, since $l\le c<p$. For $l<k<h$, $1\le s-k+1\le n$, so (1) propagates a pair of consecutive zeros backwards to the impossible $f_l=0$. This proves the nonadjacency assertion, including pairs ending at $h$.

**Polynomial for a gap.** Fix $2\le t<p$ and replace the starting index by an indeterminate $K$. With $P_0=1$, $P_1=C-S(K+1)$, define for $v\ge2$
$$
P_v=(C-S(K+v))P_{v-1}+(K+v)AB(s-K-v+1)P_{v-2}.
\tag{2}
$$
Then $\deg_K P_v\le v$. Starting (1) at $F_K=0,F_{K+1}=1$ in $\mathbb F_p(K)$ gives $F_{K+t}=P_{t-1}(K)/\prod_{j=2}^t(K+j)$. For two zero indices $k,k+t$ inside the band, $f_{k+1}\ne0$ and all the denominator factors are in $\{1,\ldots,n\}$ modulo $p$. Hence $P_{t-1}(k)=0$.

**The gap polynomial cannot vanish identically.** Work over the Laurent series field $\mathbb F_p((K^{-1}))$, using formal substitution for integer translates of $K$. The consecutive-ratio equation for (1) is
$$
r(K)=\frac{C-SK+AB(s-K+1)/r(K-1)}{K+1}.
\tag{3}
$$
It has a formal solution with constant term $-A$ and another with constant term $-B$. Indeed, the transformation on constant terms is $x\mapsto-S-AB/x$, with these two fixed points. At each subsequent coefficient the corresponding previous unknown on the right is multiplied by $B/A$ or $A/B$, respectively. Translation by $-1$ leaves the coefficient of the new unknown unchanged. Since $A\ne B$, coefficient matching uniquely defines both series at every order.

Write $r_A(K)=-A(1+a_A/K+b_A/K^2+O(K^{-3}))$. Using $r_A(K-1)=-A(1+a_A/K+(a_A+b_A)/K^2+O(K^{-3}))$ in (3) gives
$$
-A(1+a_A)=C-B(s+1+a_A),\qquad
-A(a_A+b_A)=B(a_A^2+sa_A-b_A).
$$
Consequently
$$
a_A=-c-1,\quad b_A=(c+1)+\frac{Be(c+1)}{A-B},\qquad
a_B=-e-1,\quad b_B=(e+1)+\frac{Ac(e+1)}{B-A}.
\tag{4}
$$

By linearity the $t$-step value in (1) is a rational linear combination of $F_K,F_{K+1}$. If $P_{t-1}$ were identically zero, (2) shows the coefficient of $F_{K+1}$ would vanish. In particular the values resulting from $F_K=1$ and $F_{K+1}=r_A(K)$ or $r_B(K)$ would be equal. These values are $\prod_{j=0}^{t-1}r_A(K+j)$ and $\prod_{j=0}^{t-1}r_B(K+j)$. For either branch with leading constant $-E$, the product is
$$
(-E)^t\left[1+\frac{ta_E}{K}
 +\frac{tb_E+\binom t2(a_E^2-a_E)}{K^2}+O(K^{-3})\right].
$$
Equality first requires $A^t=B^t$. As $t\ne0$ in the field, (4) then requires $a_A=a_B$, hence $c=e=m$ as actual digits. Equality at the next order would require
$$0=b_A-b_B=\frac{m(m+1)(A+B)}{A-B}.$$
In any row admitting a gap of length $t$ the equal exponents $m=0,n$ are impossible: either gives $\ell=1$. Thus for $A+B\ne0$ every gap polynomial needed for a row is nonzero, even when $A/B$ has small multiplicative order. The second-order comparison is essential in that case.

**Progression parameters and counting.** For the forms $1\cdot X+jY$ with $j=0,1,2,3$, $A/B$ is a cross-ratio of these directions. For instance, taking the forms at $0,1$ as coordinates, those at $2,3$ are $-X+2Y,-2X+3Y$, giving $A/B=4/3$. The complete list for reordered pairs is $4/3,3/4,-1/3,-3,4,1/4$, obtained by inversion and $r\mapsto1-r$. None equals $-1$ in characteristic $p\ge11$. Thus $A+B\ne0$ for all three pair partitions, on either choice of which pair is fixed. This proves the same gap claim for columns.

If $z\ge1$, let $g_t$ count successive gaps of length $t$ in that row. There are no gaps of length one. Their starting positions are distinct residues modulo $p$ because $0\le l\le h\le p-1$. By (2) and nonvanishing, $g_t\le t-1$ for every $2\le t\le\ell-1<p$. Also $\sum g_t=z-1$ and $\sum t g_t\le\ell-1$. For each $T$ in the statement,
$$
z-1\le\frac{\ell-1}{T}+\sum_{2\le t<T}(1-t/T)(t-1)
=\frac{\ell-1}{T}+\frac{(T-1)(T-2)}6 .
$$
This also bounds $z=0$. Nonadjacency and $f_l\ne0$ give $z\le\lfloor\ell/2\rfloor$.

In fact $f_h\ne0$ too: reversing the generating polynomial of degree $s$ divides out its nonzero leading coefficient and replaces $A,B$ by $A^{-1},B^{-1}$, while $s-h=l$. Thus if there are any zeros, their span is at most $\ell-3$. One may replace $\ell-1$ by $\ell-3$ in the displayed gap bound for $\ell\ge3$, and the adjacency cap by $\lfloor(\ell-1)/2\rfloor$.

## Three pairings and the entropy available before deletions

All logarithms in this subsection are natural. Write $n=p-1$, $u_j=i_j/n-1/2$ and $V=(p+1)/(12(p-1))$, the variance of a uniform centered digit. Use the three partitions $12|34,13|24,14|23$. For a partition $k=1j|\ell m$, fixing $s=i_1+i_j$ leaves a square degree block of order $b_s=p-|s-n|$. Give $s$ mass $b_s/p^2$. Within each block choose a law on the surviving entries with both the row and column uniform, and denote the resulting law by $P_k$. The two designated pairs each have independent uniform digits. In particular $P=(P_1+P_2+P_3)/3$ has the required four uniform marginals.

Such a law exists in every block. Index rows and columns by increasing first digit of the designated pair. The coefficient recurrence rules out adjacent missing entries in each row and column. Both endpoints survive, by applying the endpoint calculation in either order. Partition the rows and columns into consecutive pairs and, at odd block orders, a singleton endpoint. Choose row and column groups independently with probabilities proportional to their sizes. Every $2\times2$ group contains a supported permutation, since it has no empty row or column. Use a uniform permutation matching in a group with missing entries and independent uniforms in the other groups, including groups incident to an endpoint singleton. The entropy deficit within each block, relative to uniform independent row and column, is at most $\log 2$. The sharper block repairs may be substituted without changing any of the calculations below.

Let $E_k$ be the expected within-block deficit for the chosen repair, with the expectation over $s$ and its mass $b_s/p^2$. Then
$$
 H(P_k)=3\log p-\sum_s\frac{b_s}{p^2}\log\frac{p}{b_s}-E_k
 \ \ge\ 3\log p-\tfrac12-E_k.
$$
Indeed the sum is twice the trapezoidal rule on the mesh $1/p$ for the concave function $x\log(1/x)$, whose integral is $1/4$. In particular $h\ge3\log p-\tfrac12-\log 2$ from the elementary repair alone. For $p\ge11$ this exceeds $\log p+2\log((p+1)/2)$, so every rank-one direction with primitive generator of infinity norm at least two already satisfies the required CVZ inequality.

For the ordinary swaps, averaging the partitions gives an additional entropy gain which is independent of the block repairs. Put $Y_k=(u_1+u_j)^2$ for the split indexed by $j$. The zero-sum slice implies $\sum_kY_k=\sum_{j=1}^4u_j^2$ pointwise. For any of the four-uniform-marginal laws, the expected right side is $4V$. Under $P_k$, $Y_k$ has exactly the law of $Y=(U+U')^2$ for independent uniform centered digits. The variational inequality $D(\mu\|\nu)\ge E_\mu\log f-\log E_\nu f$, applied to $f=1+3Y_k$, and concavity of the logarithm yield
$$
 \begin{split}
 H(P)-\tfrac13\sum_k H(P_k)
 &=\tfrac13\sum_kD(P_k\|P)\\
 &\ge E\log(1+3Y)-\log(1+4V)=G_p .
 \end{split}
$$
This argument needs only the designated independent pairs and the exact single-coordinate marginals. It applies even when the repaired laws have zero mass on some surviving tuples.

Consider a swap whose fixed digits are $a,b$ and whose two remaining digit pairs are $(c,d),(e,f)$. Use the weight $\psi(u)=\exp(3u^2/2)$ on each of these six digit variables. Write $w_i=\psi(i/n-1/2)$ and $B_s=\sum_{i+j=s}w_iw_j$, with indices in $\{0,\dots,n\}$. Since $w_{n-i}=w_i$, the full-slice partition function, divided by $p^4$, is
$$
 W_0=p^{-4}\sum_{s=0}^{2n}B_s^3 .
$$
Let $d$ be the fraction of the full six-digit weight lost when one requires both entries of the collision pair to survive. The simultaneous membership condition counts each ordered pair only once. Any law on this swap relation with uniform single-digit marginals satisfies
$$
 H(Q)\le 4\log p+\log W_0+\log(1-d)-9V .
$$
This is the Gibbs entropy inequality, since each of the six digit variables has expected log weight $3V/2$. Thus with $\bar E=(E_1+E_2+E_3)/3$,
$$
 h-\frac{\log p+2H(Q)}3
 \ \ge\ G_p-\tfrac23\log W_0-\bar E+\tfrac23d .
$$
Here we used $6V\ge1/2$ and $-\log(1-d)\ge d$. It suffices to control the net deletion cost $\bar E-2d/3$ simultaneously for the six fixed pairs.

The standard-library certificate [baseline verifier](../verifiers/subrank/mixture.py) gives $G_p>0.05440570$, $W_0<1.00388285$ and $G_p-\tfrac23\log W_0>0.05182215$ nats for every $p\ge1000$. For every $p\ge2000$ the corresponding bounds are $0.05465598$, $1.00312982$ and $0.05257270$; for every $p\ge5000$ they are $0.05480606$, $1.00268050$ and $0.05302146$. The proof of these numerical inequalities is uniform in the inverse grid size. For the Gibbs partition one bounds $e^y$ above by $1+y+y^2/2+y^3/6+y^4/22$ on $0\le y\le3/8$ and sums polynomial convolutions exactly. For $G_p$, set $f(x)=\log(1+3x^2)$. The triangular law gives
$$
 E f(|U+U'|)=\frac{2}{p^2}\sum_{r=1}^n(p-r)f(r/n).
$$
The trapezoidal error for $(1-x)f(x)$ is bounded by $10/(12n^2)$. This and monotonicity of $f$ show that the last expectation is at least $2\int_0^1(1-x)f(x)\,dx$ for $n\ge999$. The integral is bounded below on a 512-cell mesh with rational logarithm bounds. All comparisons in the verifier use fractions of integers. The baseline estimates apply to every such supported coupling. The AP-specific row and column estimates enter when bounding $\bar E-2d/3$, a separate step.

## Charging holes to deleted swap pairs

Let $\rho$ be the fraction of holes in this square. The per-row gap lemma above bounds the fraction missing from *each* row and column by
$$
 t(x)=\min\left(\frac12,\min_{1\le b\le64}
       \left[\frac1{b+1}+\frac{1+b(b-1)/6}{x}\right]\right),
 \qquad x=m .
$$
For the $1/2$ bound use no adjacent zeros and nonzero boundary coefficients. For $T=b+1$, charge each consecutive zero gap $d$ by $d/T+(1-d/T)_+$; the individual-row AP lemma bounds the number at distance $d$ by $d-1$. Summing gives at most $1+(m-1)/T+b(b-1)/6$ zeros. The displayed relaxation is nonincreasing in $x>0$, and is valid if $T>m$ as the added summands are nonnegative.

**Repair entropy.** There is a nonnegative density on the allowed entries with the designated row/column sums and entropy loss at most $k(t(m))\rho$ nats within the square, where
$$
 k(t)=\begin{cases}(1-2t)^{-1}&t<1/5,\\ 2.773&t\ge1/5.\end{cases}
$$
For the first branch let $H$ be the zero-one hole indicator, with row means $a_i$, column means $b_j$, and grand mean $\rho$. For any array $h$ let $\Pi h$ be the row mean plus the column mean minus the grand mean, evaluated at each entry. On additive arrays define $T\psi=\Pi(H\psi)$. Its sup norm is at most $3t$, so the series for $\psi=(I-T)^{-1}(a_i+b_j-\rho)$ converges and $\|\psi\|_\infty\le 2t/(1-3t)<1$. Taking row and column means of its defining equation proves $(1-H)(1+\psi)$ has all desired sums. To bound its energy, let the normalized bipartite incidence Gram have diagonal row/column occupancy and cross entries $(1-H_{ij})/m$. The full square has positive eigenvalues 1 and 2. Its one-dimensional kernel consists of opposite row and column constants. Deletion has maximum absolute row sum at most $2t$, hence on the kernel's orthogonal complement the new gap is at least $1-2t$. The additive correction has normalized allowed energy
$$
 \mathbb E[(1-H)\psi^2]\le\frac{\mathbb E_i a_i^2+\mathbb E_j b_j^2}{1-2t}
 \le\frac{2t\rho}{1-2t},
$$
by the Gram identity applied to the row and column deficits $(a,b)$. Consequently its squared chi divergence relative to all $m^2$ equiprobable entries is at most $\rho/(1-2t)$. Relative entropy is at most $\log(1+\chi^2)\le\chi^2$.

For the second branch, partition each axis into consecutive pairs and possibly a boundary singleton. Every rectangle meeting a singleton is intact. Within every contaminated $2\times2$ rectangle the holes are nonadjacent in both axes, so one of the two permutations is entirely allowed. Give its two cells density 2, the others density 0. Keep density 1 in each intact rectangle. All local row and column sums are preserved, and the lost entropy is at most $4\log2$ per missing-cell probability in the square. The verifier checks $4\log2<2.773$. Since the split sum distribution remains fixed, the entropy of a repaired partition law decreases by at most $p^{-3}\sum_{\rm holes} k(t(m))/(m/p)$.

**The swap deletion saving.** Fix a swap relation, say the two shared legs belong to partition 1. Write $s_i$ for the three signed pair sums of centered digits, taking the pair containing a designated leg in each partition. Then $\sum_i s_i^2=\sum_{j=1}^4u_j^2$ and $\sum_i|s_i|\le1$. Indeed the inverse formulas for the four digits are the four signed half-sums of the three $s_i$, up to an overall sign on each. Set $r_i=m_i/p$; then $1-r_i=(n/p)|s_i|$. In particular their three nonnegative deviations $1-r_i$ sum to at most 1. Let $W_0$ and $W'$ be the Gibbs partition sums on the full swap relation and the true swap relation divided by $p^4$, with weight $\exp(\beta\sum_{\rm six}u^2)$. Here the full true swap relation includes all ordered pairs of allowed edges with that fixed pair. A subset only decreases the partition sum.

For a shared pair $z$, let $L_z$ be the sum of $\exp(\beta(u_c^2+u_d^2))$ over the full complementary fiber, and $D_z$ the sum over its holes. Its contribution to $p^4(W_0-W')$ is $\exp(\beta\sum_{z}u^2)D_z(2L_z-D_z)$. The fiber has length $m=m_1$,
$$
 D_z/m\le t(m)e^{\beta/2},\qquad
 L_z/m\ge \exp\left(\beta\left[\frac{(p-m)^2}{2n^2}
                            +\frac{m^2-1}{6n^2}\right]\right).
$$
The latter follows by Jensen, averaging the squared digits of the $m$ complementary ordered pairs. Since $-\log(W'/W_0)\ge(W_0-W')/W_0$, and the swap entropy enters with factor $2/3$, the pressure improvement is at least $p^{-3}\sum_{\rm holes}T$, where
$$
 T=\frac{2}{3W_0}\exp\left(\beta\sum_i s_i^2\right)r_1
 \left[2\exp\left(\beta\left[\frac{(p-m_1)^2}{2n^2}
               +\frac{m_1^2-1}{6n^2}\right]\right)-t(m_1)e^{\beta/2}\right] .
$$
Every $T$ is nonnegative. On the entropy side, mix the three repaired laws equally. The three-pairing calculation above gives a uniform lower bound on their Jensen-Shannon gain solely from the two independent, uniform legs in each designated pair. Thus the net penalty in the comparison with the full-slice baseline is at most
$$
 p^{-3}\sum_{\rm holes}[A-T]_+,\qquad
 A=\frac13\sum_{i=1}^3 k(t(m_i))/r_i.
$$
All expressions are invariant under interchange of the two nonswap partitions.

**Uniform enumeration of the excess.** Assign each hole to any one partition minimizing $m_i$, and call that length $m$, $r=m/p$. For a given partition and $m$ there are at most two signs of the pair sum and at most $m^2t(m)$ holes per sign. On the corner $r\le e=1/20$, the other two radii are at least $1-e$. Dropping the nonnegative saving, the contribution of all three possible choices of shortest partition is at most
$$
 \frac2P\sum_{j=1}^{Pe}R_j t(j)
 \left[k(t(j))+\frac{2k(t(P(1-e)))R_j}{1-e}\right],
 \qquad R_j=(j+1)/P.
$$
To see the discretization bound, replace the factor $1/p$ for each integer $m$ by integration over $( (m-1)/p,m/p]$ with dummy parameter $v$. If $j=\lceil Pv\rceil$, then $m\ge j$ and $m/p\le v+1/P\le R_j$. The three orientation counts cancel the $1/3$ in $A$. The certified corner bound is $0.001783$ nats.

On $r>e$, subdivide the same dummy $v$ into 200 equal intervals. Start with interval number $\lfloor(e-1/P)200\rfloor$, since every $v$ then satisfies $v>e-1/P$. For the interval with lower endpoint $i/200$, use
$$
 l=\max(e,i/200),\qquad h=\min(1,(i+1)/200+1/P).
$$
Thus $l\le r\le h$, and the count factor for each shortest partition, including both signs, is at most $2h^2 t(Pl)/200$. Divide each of the other two deviations $1-r_j$ into bins of width $1/100$; include a pair of bins whenever both lower endpoints are at most $1-l$ and their sum is at most $h$. These tests retain every possible true point by the shortest choice and the octahedron constraint. Additional impossible combinations only weaken the bound.

For each axis use the lower radius $R$ and lower deviation $d$ of its box; these are $l,1-h$ on the shortest axis. For either other axis with lower deviation $j/100$ they are $1-(j+1)/100,j/100$. Its contribution to $A$ is at most $k(t(PR))/(3R)$. The exponential factor from this axis in $T$ is at least $\exp(\beta d^2)$. On the designated fixed-pair axis the remaining factor in $T$ is at least
$$
 \frac{2R}{3(1.004)}
 \left[2\exp\left(\beta\left[\frac{d^2}{2}
                    +\frac{R^2-P^{-2}}{6}\right]\right)-2.118t(PR)\right].
$$
Here $W_0<1.004$ follows from the baseline enclosure, $e^{\beta/2}<2.118$, and the quantity in brackets is positive. The verifier uses exact degree-16 Taylor lower bounds for exponentials and outward rounding to integer units $10^{-9}$ for each factor. For each $v$-interval it takes the largest upper bound on $[A-T]_+$ from the two-dimensional bins, first with the shortest partition as the fixed pair and then with either other choice as the fixed pair. Multiply the second maximum by two. All counts use the exact dummy intervals, independently of $p$, and no estimate assumes that the prime is a multiple of either grid size.

The resulting two interior bounds are $0.018894$ and $0.019796$ nats. With the corner, the full excess is at most $0.040472$ nats, with the final number rounded from the exact aggregate before rounding its components. This is smaller than the baseline surplus $0.05257270$ for $p\ge2000$. The swap rank-one inequality follows at every AP prime $p\ge2000$. The proof applies to each of the six choices of shared pair by relabeling. All numeric bounds in this enumeration are reproducible with [excess verifier](../verifiers/subrank/ap_swap_excess.py).
