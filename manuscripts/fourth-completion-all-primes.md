# Fourth-completion entropy slack across all primes $p \ge 5$

**Proposition (`C03`).** For each prime $p\ge5$, let $S_p=\{(a,b,c)\in\{0,\dots,p-1\}^3:a+b+c=p-1\}$, let $Z_p(t)=\sum_{j=0}^{p-1}t^j$, and let $\theta_p\in(0,1)$ be the unique positive solution of $\sum_{j=0}^{p-1}(j-(p-1)/3)t^j=0$. Write $v^{(p)}_j=\theta_p^j/Z_p(\theta_p)$, so $2^{H_2(v^{(p)})}=\Gamma_{p,3}$. Let $P_*^{(p)}$ be the unique law on $S_p$ maximizing Shannon entropy subject to all three single-coordinate marginals equaling $v^{(p)}$, and let $\eta_*^{(p)}$ be its pushforward on $\mathbb Z/p\mathbb Z$ under $D(a,b,c)=(3(c+1)-a)/2\bmod p$. Then for **every prime $p\ge5$**,

$$
\Delta_p := H_2(\eta_*^{(p)}) - H_2(v^{(p)}) > 0.023\text{ bits},
$$

and in fact $P_*^{(p)}$ is strictly positive on all of $S_p$. On the finite range $5\le p\le251$, exact rational certificates establish $\Delta_p>0.10185$ bits.

Together with Theorem 1 and the rational product-law approximation in the [main matchings manuscript](four-colored-progression-matchings.md), this proves $L_p\ge\Gamma_{p,3}$ for every prime $p\ge5$. All computations are reproducible via [`verifiers/fourth_completion/verify_all.py`](../verifiers/fourth_completion/verify_all.py).

---

## 1. Exact fibre count and the KL variational lower bound

Since $2\in\mathbb F_p^\times$, $D(a,b,c)=(3(c+1)-a)/2\bmod p$ has the same level sets as $T(a,b,c)=3c-a\bmod p$, so $H_2(\eta_*^{(p)})=H_2(T_\# P_*^{(p)})$.

**Lemma 1 (constant fibre size).** For every prime $p\ge5$ and every residue $t\in\mathbb Z/p\mathbb Z$, the fibre $F_t=\{(a,b,c)\in S_p:3c-a\equiv t\pmod p\}$ has cardinality $(p+1)/2$.

*Proof.* For each $c\in\{0,\dots,p-1\}$, let $a(c)=(3c-t)\bmod p\in\{0,\dots,p-1\}$ and $b(c)=(t-1-4c)\bmod p\in\{0,\dots,p-1\}$. Because $p\ge5$ is prime, $3$ and $-4$ are invertible modulo $p$, so both $c\mapsto a(c)$ and $c\mapsto b(c)$ permute $\{0,\dots,p-1\}$. Hence

$$
\sum_{c=0}^{p-1}\bigl(a(c)+b(c)+c\bigr)=3\cdot\frac{p(p-1)}2.
$$

For each $c$, $a(c)+b(c)+c\equiv(3c-t)+(t-1-4c)+c=-1\pmod p$ and $0\le a(c)+b(c)+c\le 3p-3$, so $a(c)+b(c)+c\in\{p-1,2p-1\}$. Writing $N_1$ for the number of indices $c$ with $a(c)+b(c)+c=p-1$, we have $N_1(p-1)+(p-N_1)(2p-1)=3p(p-1)/2$, giving $N_1=(p+1)/2$. A triple $(a,b,c)\in\{0,\dots,p-1\}^3$ with $3c-a\equiv t\pmod p$ and $a+b+c=p-1$ satisfies $b\equiv p-1-a-c\equiv t-1-4c\pmod p$, so $|F_t|=N_1=(p+1)/2$. $\square$

Set $K=(p+1)/2$, so $|S_p|=pK=p(p+1)/2$. For any probability law $R$ on $S_p$ whose three single-coordinate marginals equal $v^{(p)}$, the chain rule and Lemma 1 give

$$
H_2(T_\# P_*^{(p)})=H_2(P_*^{(p)})-H_2(P_*^{(p)}\mid T)\ge H_2(P_*^{(p)})-\log_2 K\ge H_2(R)-\log_2 K.
$$

Since $\log_2|S_p|-H_2(R)=D_{\mathrm{KL}}(R\Vert\mathrm{Unif}(S_p))/\ln 2$ (with $D_{\mathrm{KL}}$ in nats) and $|S_p|/K=p$, subtracting $H_2(v^{(p)})=\log_2\Gamma_{p,3}$ yields

$$
\Delta_p \ge \frac{\ln(p/\Gamma_{p,3})-D_{\mathrm{KL}}(R\Vert\mathrm{Unif}(S_p))}{\ln 2}.
\tag{1}
$$

---

## 2. Finite range $5\le p\le251$: signed permutation-orbit repair

Put $n=p-1$. In [`verify_finite.py`](../verifiers/fourth_completion/verify_finite.py), iterative scaling proposes positive integers $w_0,\dots,w_n\ge1$, defining a symmetric rational product law $Q(a,b,c)=w_aw_bw_c/W$ on $S_p$ with marginal $m_i$ ($0\le i\le n$). Since $Q$ is supported on $a+b+c=n$, both $m$ and $v^{(p)}$ have mean $n/3$.

Write $\delta_i=v^{(p)}_i-m_i$ and $c_i=\sum_{j=i}^n\delta_j$ for $1\le i\le n$. Equal means give $\sum_{i=1}^n c_i=\sum_{j=1}^n j\delta_j=0$. For each $2\le i\le n$, let $B_i$ be the uniform distribution on the $S_3$-orbit of $(0,n-i,i)\in S_p$ minus the uniform distribution on the $S_3$-orbit of $(1,n-i,i-1)\in S_p$. Every point mass of $B_i$ has magnitude at most $1$. Its single-coordinate marginal satisfies $3\,\mathrm{marg}(B_i)=(e_0-e_1)+(e_i-e_{i-1})=E_i-E_1$, where $E_i=e_i-e_{i-1}$. Setting $C=\sum_{i=2}^n 3c_i B_i$ and using $c_1=-\sum_{i=2}^n c_i$,

$$
\mathrm{marg}(C)=\sum_{i=2}^n c_i(E_i-E_1)=\sum_{i=1}^n c_i E_i=\sum_{j=0}^n\delta_j e_j=\delta.
$$

Fix $\epsilon=10^{-4}$ and verify $3\sum_{i=2}^n|c_i|<\epsilon\min_{S_p}Q$ using 75-bit integer Horner brackets for $\theta_p$. Then $R=(1-\epsilon)Q+(\epsilon Q+C)$ is **strictly positive** on all of $S_p$ with exact marginals $v^{(p)}$ and nonnegativity of $\epsilon Q+C$. By concavity of Shannon entropy, $H(R)\ge(1-\epsilon)H(Q)+(0)$. Pure-rational `atanh` series bounds enclose $H(Q)$, $H(v^{(p)})$, and $\ln K$, certifying $\Delta_p\ge 0.10185218$ bits across all 52 primes $5\le p\le251$.

---

## 3. Infinite tail $p\ge251$: Multinomial simplex coupling

Set $N=p-1\ge250$, $h=1/(N+2)=1/(p+1)\in(0,1/252]$, $d=1-\theta_p$, and $L=d/h=(p+1)(1-\theta_p)$.

**Exact Binomial marginal lift.** Consider the density $f(x)=f(1)(1-hL(1-x))^{-1/h}$ on $[0,1]$. For $0\le j\le N$, substituting $t=x/(\theta_p+(1-\theta_p)x)$ (for which $dt/dx=\theta_p/(\theta_p+(1-\theta_p)x)^2$ and $1-hL(1-x)=\theta_p+(1-\theta_p)x$) gives

$$
\int_0^1\binom{N}{j}x^j(1-x)^{N-j}\bigl(\theta_p+(1-\theta_p)x\bigr)^{-(N+2)}\,dx
=\theta_p^{j-(N+1)}\int_0^1\binom{N}{j}t^j(1-t)^{N-j}\,dt
=\frac{\theta_p^{j-(N+1)}}{N+1}.
$$

Thus normalizing $f$ to unit integral forces $f(1)=(N+1)(1-\theta_p)\theta_p^{N+1}/(1-\theta_p^{N+1})=1-(N+3)d/3$, and pushing $f$ through $\mathrm{Binomial}(N,x)$ yields $v^{(p)}$ identically. In particular $\int_0^1 xf(x)\,dx=1/3$, equivalently $\int_0^1(u-2/3)m(u)\,du=0$ for $u=1-x$ and $m(u)=(1-hLu)^{-1/h}$. [`continuum_parameters.py`](../verifiers/fourth_completion/continuum_parameters.py) encloses $2.13868032<L(h)<2.14912581$, $0.28362473<f(1)<0.28427762$, and $\ln(p/\Gamma_{p,3})>0.166$ nats uniformly on $0\le h\le 1/252$.

**Symmetric 2-simplex lift and Fredholm solvability.** On the 2-simplex $\Delta_2=\{(x,y,z)\in\mathbb R_{\ge0}^3:x+y+z=1\}$ (equipped with area element $dy\,dx$, on which uniform probability has constant density $2$), seek a symmetric density

$$
q(x,y,z)=f(1)\left[6\left(\frac{yz}{(1-x)^3}+\frac{zx}{(1-y)^3}+\frac{xy}{(1-z)^3}\right)+G(1-x)+G(1-y)+G(1-z)\right].
\tag{2}
$$

Integrating $6\bigl(\frac{y(u-y)}{u^3}+\frac{(1-u)(u-y)}{(1-y)^3}+\frac{(1-u)y}{(1-u+y)^3}\bigr)$ over $0\le y\le u$ gives $1+6u^2$, matching $m(0)=1$ at the corner $u=0$ ($x=1$). The remaining $x$-marginal equation at $x=1-u$ is

$$
(\mathcal LG)(u):=uG(u)+2\int_{1-u}^1 G(s)\,ds = m(u)-1-6u^2.
\tag{3}
$$

Note that $G_{\mathrm{null}}(u)=u-2/3$ satisfies $\sum_{\mathrm{cyc}}G_{\mathrm{null}}(1-x)=0$ on $\Delta_2$, hence $\mathcal LG_{\mathrm{null}}\equiv0$. Dually, integrating $(u-2/3)(\mathcal LG)(u)$ on $[0,1]$ by parts vanishes identically, and $\int_0^1(u-2/3)(1+6u^2)\,du=-1/6+1/6=0$. Because $L(h)$ solves $\int_0^1(u-2/3)m(u)\,du=0$, the right-hand side of (3) is automatically orthogonal to the cokernel $\mathrm{span}(u-2/3)$.

Differentiating (3) yields $G(u)+uG'(u)+2G(1-u)=m'(u)-12u$. Expanding around $u=1/2$ in $w=u-1/2\in[-1/2,1/2]$ with $G(1/2+w)=\sum_{j\ge0}a_jw^j$ and $m'(1/2+w)=\sum_{j\ge0}b_jw^j$ gives

$$
\bigl(j+1+2(-1)^j\bigr)a_j+\frac{j+1}2 a_{j+1}=r_j,
\qquad r_0=b_0-6,\ r_1=b_1-12,\ r_j=b_j\ (j\ge2).
$$

At $j=1$ the coefficient of $a_1$ vanishes (reflecting the gauge freedom $G\mapsto G+c(u-2/3)$). Fix the gauge $a_1=-9/5$, determine $a_j$ ($j\ge2$) by backward iteration of the recurrence, and set $a_0=(b_0-6-a_1/2)/3$. For the resulting analytic function $G$, the residual $E(u):=(\mathcal LG)(u)-(m(u)-1-6u^2)$ satisfies $E(0)=0$ and $E'(u)=k(u-\tfrac12)$ with $k:=a_2-(b_1-12)$ (since every $w^j$ coefficient of $E'$ with $j\ne1$ vanishes by construction), hence $E(u)=\frac{k}{2}(u^2-u)$. Integrating against $u-\tfrac23$ gives $\int_0^1(u-\tfrac23)E(u)\,du=\frac{k}{72}$, whereas $\int_0^1(u-\tfrac23)(\mathcal LG)(u)\,du=\int_0^1(u-\tfrac23)(1+6u^2)\,du=\int_0^1(u-\tfrac23)m(u)\,du=0$; therefore $k=0$, so $a_2=b_1-12$ holds automatically and $(\mathcal LG)(u)=m(u)-1-6u^2$ identically on $[0,1]$. Iterating backwards from $j=20$ (where $|j+1+2(-1)^j|\ge19$ contracts the truncation interval $[-10^{-9},10^{-9}]$ by $\le 21/(2\cdot19)<1$) across 64 rational subintervals of $h\in[0,1/252]$, [`continuum_coefficients.py`](../verifiers/fourth_completion/continuum_coefficients.py) encloses $a_0,\dots,a_7$ (checking overlap of the $b_1-12$ and $a_2$ enclosures across all 64 boxes) with uniform tail $\sum_{j\ge8}|a_j|2^{-j}<0.00004$.

**Positivity, Multinomial data processing, and KL enclosure.** On the chamber $x\ge y\ge z$ (six-fold symmetric), change variables to $t=1-x$, $s=y/t\in[1/2,1]$, $r=t(1+s)\in[0,1]$, with Jacobian $dy\,dx=\frac{t}{1+s}\,dr\,ds$. Cancellation of $t$ against $(1-x)^3=t^3$ leaves the mass density bounded everywhere up to $r=0$. Subdividing $[0,1]\times[1/2,1]$ into $96\times96$ cells with outward-rounded 32-digit `Decimal` interval arithmetic (clamping `potential(u)` to $[0,1]$ and integrating the logarithmic cell term $\log(r_{\mathrm{hi}}/r)$ analytically at $r=0$), [`continuum_entropy.py`](../verifiers/fourth_completion/continuum_entropy.py) certifies $\min_{u\in[0,1]}G(u)>0.09812>0$—so $q>0$ strictly on the open simplex—and $D_{\mathrm{KL}}(q\Vert 2)<0.149724$ nats.

Pushing $q(x,y,z)$ through the Markov kernel $\mathrm{Multinomial}(N;x,y,z)$ produces a **strictly positive** discrete coupling $R>0$ on $S_p$ whose single-coordinate marginals equal the $\mathrm{Binomial}(N,x)$-pushforward of $f$, namely $v^{(p)}$, while sending the constant density $2$ to $\mathrm{Unif}(S_p)$ (by Dirichlet-multinomial beta identities). By data processing for KL divergence,

$$
D_{\mathrm{KL}}(R\Vert\mathrm{Unif}(S_p))\le D_{\mathrm{KL}}(q\Vert 2)<0.149724\text{ nats}.
$$

Inserting $\ln(p/\Gamma_{p,3})>0.166$ nats and $\ln 2<0.7$ into (1) gives $\Delta_p>(0.166-0.149724)/0.7>0.023$ bits for every prime $p\ge251$. $\square$
