# A uniform cutoff for four pairwise independent forms

For every prime $p\ge42{,}500$ and every four pairwise independent forms, the true minimal-degree support admits positive uniform-marginal weights with $p^3\sum P^2<1.64155$. The uniform swap-entropy deficit of $0.74415$ nats proves the swap collision test.

Use the effective tail lemma’s sampling, transport and gap-counting estimates. Write $n=p-1,\ D_t=D_p(t),\ H=G-G'$, and let $\epsilon_t$ be the per-digit number of holes divided by $p^2$. Use the four-leg Hilbert inner product $p^{-1}\sum_{i,t}f_i(t)h_i(t)$. Represent a common potential by its scalar vector.

## A uniform six-marginal upper bound for swap collisions

Let $n=p-1$, $p\ge103$, and let a rank-one collision fix two digits and vary the other two by opposite increments. Write $Q$ for any probability law on such pairs with all coordinate marginals uniform. In natural-log units,

$$H(Q)<4\log p-0.74415.$$

To prove this, put $\tau_i=(2i-p+1)/p$, $f_i=1+\tau_i^2/2$, and $F_s=\sum_{i+j=s}f_i f_j$. Label the two fixed digits $a,b$, and the two free pairs $c,d$ and $c',d'$. Weight a collision on the full slice by $f_af_bf_cf_df_{c'}f_{d'}$. Since $F_s=F_{2n-s}$, the partition function is $Z=\sum_{s=0}^{2n}F_s^3$. Relative entropy against this normalized law and uniformity of the six digit marginals give

$$H(Q)-4\log p\le\log(Z/p^4)-\frac6p\sum_{i=0}^{n}\log f_i.$$

This remains valid after imposing any support restrictions. For a numerical bound, put $y_i=f_i-1$ and lower-bound $\log f_i$ by $L_i=y_i-y_i^2/2+y_i^3/3-y_i^4/4$. Both $Z/p^4$ and the average of $L_i$ are rational polynomials in $p^{-2}$. The [rational verifier](../verifiers/subrank/swap.py) records their coefficients and proves the identities by exact evaluations at $p=1,\ldots,17$. Indeed, for $s<p$, $4p^4 F_s$ is the sum from $i=0$ through $s$ of a polynomial of total degree at most four in $p,s,i$. Power summation makes the result a polynomial of degree at most five in $p,s$. Reverse the other half by symmetry, cube, and sum to see that $64p^{16}(Z/p^4)$ has degree at most 16 in $p$. Similarly $p^9$ times the average of $L_i$ has degree at most nine. The verifier bounds both polynomials on $0\le p^{-2}\le103^{-2}$ with rational arithmetic, then certifies the logarithmic comparison by a lower Taylor bound for the exponential. Thus the rank-one swap test holds whenever $h\ge3\log p-0.49610$ in natural units.

## Repair on the common-even subspace

**Symmetries of the actual zeros.** Work in $R=\mathbb F_p[X,Y]/(X^p,Y^p)$. The coefficient of $X^nY^n$ is the moment on total degree $2n$. Every invertible linear change of variables induces an automorphism of $R$ by Frobenius and acts by a nonzero scalar in top degree. Every double transposition of the four projective lines preserves their cross-ratio, so a projectivity over $\mathbb F_p$ realizes it. The four leg scalars are nonzero. This proves invariance under the transitive Klein four group.

Take the first two forms as $X,Y$. Let $B_d(g)$ be the substitution matrix of the other two forms on the monomial basis of $R_d$. All four entries of $g$ are nonzero. The moment with digits $(i,j,k,l)$ is row $(n-i,n-j)$, column $(k,l)$ of $B_{k+l}(g)$. Multiplication followed by extraction of the top coefficient perfectly pairs $R_d$ with $R_{2n-d}$, pairing complementary monomials. Thus $B_{2n-d}(g)$ equals a scalar times the inverse transpose of $B_d(g)$, with both index sets complemented. In addition the diagonal Fischer form on $R_d$, with squared norm $a!b!$ on $X^aY^b$, is nonsingular and carries substitution by $g$ to substitution by $g^{\mathsf T}$ under adjunction. This follows by monomial expansion. In the ordinary homogeneous component the discarded monomials pair to zero whenever one exponent is at least $p$, so the identity descends to the truncated component. Finally $g^{-{\mathsf T}}$ is related to $g$ by invertible diagonal row and column scalings, since the two matrices have the same ratio of the products of their diagonal and off-diagonal entries. Thus $B_d(g^{-1})^{\mathsf T}$ has the same zeros as $B_d(g)$. Combining the two pairings proves that the moment vanishes exactly when the moment at $(n-i,n-j,n-k,n-l)$ does. Consequently $G,H$ preserve the common-even subspace.

**Positive Green operator.** Fold by $r=\min(t,n-t)$ with multiplicity $m_r$. On even vectors one off-diagonal block is $B=J\,\mathrm{diag}(m_r)/p^2$, with $J_{rs}=(p+1)/2+\min(r,s)$. Hence $G=D+3B$ on common-even vectors. The cumulative-sum factorization of $J$ has diagonal increments $((p+1)/2,1,\ldots,1)$. Its inverse is tridiagonal with off-diagonal entries $-1$ and nonnegative row sums, the only strictly positive row sum occurring at zero.

Given $Gf=z$, put $v=z-Df$, $W=\mathrm{diag}(m_r/(p^2D_r))$. Then $(J^{-1}+3W)v=3Wz$. At an index where $v$ has a negative minimum, the left side is negative. Hence $v\ge0$ for $z\ge0$. Applying the same argument to $(\max z)\mathbf1-v$ gives $0\le v\le(\max z)\mathbf1$. The positive linear map $S:z\mapsto v$ therefore has sup norm at most one. With all inverses taken on the common-even space,
$$
 \|G^{-1}z\|_\infty\le4\|z\|_\infty,\qquad
 \|G^{-1}z\|_\infty\le2\|z\|_\infty\quad(z\ge0),
$$
since $D\ge1/2$ and $Df=z-Sz$.

**Positivity on the true support.** Let $s$ be the sampled continuum potential. Its residual is $\|\mathbf1-Gs\|_\infty<7/p$. The exact full-slice solution $g_0=G^{-1}\mathbf1$ thus satisfies $\|g_0-s\|_\infty<\eta=28/p$, and $0.2405-\eta<g_0<0.823+\eta$.

Fix $b=43$ and $a=1/p+(b-1)(b-2)/(6p)$. The gap bound gives $\epsilon_t\le D_t/b+a$ and $\max_t\epsilon_t\le\epsilon=3/(4b)+a$ (the exact bound uses $(D_t-1/p)/b$). The nonnegative entries of $H$ have row sum at most $4\epsilon$. Cauchy–Schwarz on each removed edge gives $H\preceq 4\,\mathrm{diag}(\epsilon_t)$ as quadratic forms. On common-even vectors $B$ is positive semidefinite, so $G\succeq D$, whence
$$
 0\preceq H\preceq\rho G,\qquad \rho=4/b+8a <0.148 .
$$
In particular $g_\tau=(G-\tau H)^{-1}\mathbf1$ exists continuously for $0\le\tau\le1$. Whenever $g_\tau\ge0$, the source $\tau H g_\tau$ is nonnegative. The resolvent estimate yields
$$
 \|g_\tau-g_0\|_\infty\le8\epsilon\|g_\tau\|_\infty
 \le8\epsilon(\|g_0\|_\infty+\|g_\tau-g_0\|_\infty).
$$
For $p\ge42{,}500$ one has $8\epsilon(0.823+\eta)/(1-8\epsilon)<0.198<0.2405-\eta$, excluding a first zero. The weights $P=p^{-3}A'^{\mathsf T}g_1$ are strictly positive and all four marginals equal $1/p$.

**Collision energy.** The full-slice energy is $C_0=\langle\mathbf1,g_0\rangle\le C+30/p+392/p^2$. Indeed the linear and quadratic terms in completing the square at $s$ are bounded above by $C+30/p$ in the sampling lemma, and the remaining residual norm squared is at most $4(7/p)^2$ while $\|G^{-1}\|_{2\to2}\le2$. Set $K=G^{-1/2}HG^{-1/2}$. Because $0\preceq K\preceq\rho I$, one has $(I-K)^{-1}-I\preceq K/(1-\rho)$. Consequently
$$
 p^3\sum P^2=\langle\mathbf1,g_1\rangle
 \le C_0+\frac{\langle g_0,Hg_0\rangle}{1-\rho}
 \le C_0+\frac{16}{1-\rho}\left(\frac{\mathbb E_p[D_tg_0^2]}b+a\,\mathbb E_p[g_0^2]\right).
$$
The inner product counts all four equal scalar components.

The continuum right-endpoint sum with 512 intervals gives $\int Dg^2<0.10886$. Its integrand in the variable $t=2|u|$ is the increasing function $F(t)^2/[d^2(3-t^2)/4]$. For transport to the grid, $\mathrm{Lip}(Dg^2)\le(0.823)^2+6(0.823)$ and $0\le D_t-D(u_t)\le1/(2p)$. The pointwise perturbation to $g_0^2$ is at most $2(0.823)\eta+\eta^2$. Together with the ordinary square estimate this gives $\mathbb E_p[D_tg_0^2]<0.110$ and $\mathbb E_p[g_0^2]<0.181$. The verifier retains the sharper rational intermediate values in the final comparison.

For every $p\ge42{,}500$ the verified upper bound for $C'=p^3\sum P^2$ is $1.64154875$. For long rank-one directions $C'(1+1/p)^2<4$. For a swap the Gibbs bound gives $H(Q)\le4\ln p-0.74415$ while $h\ge3\ln p-\ln C'$, and $3\ln C'<2(0.74415)$. The usual rank-two argument and degree lift now apply. Run the standard-library checker `python verifiers/subrank/moderate.py`. All bounds are constant or decreasing in $p$ above the cutoff.
