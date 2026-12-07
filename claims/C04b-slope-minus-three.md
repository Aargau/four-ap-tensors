# Uniform group-level upper bounds for $A + 3B$ and $X - 3Y$ (with $\mathbb F_{11}^n$ and all-primes corollaries)

**Status.** `lean-compiled` (December 6, 2026) for the unconditional selector-free abelian-group **$25/13$** bound on $A + 3B$ (sharpening both the earlier `lean-compiled` $41/21$ bound and the on-paper $37/19$ counting bound), the $\mathbb F_{11}^n$ **$25/13$** bound on $X - 3Y$ and 4-APs, and the $2$-torsion-free $47/24 < 51/26$ bounds on $X - 3Y$ across all primes $p \ge 5$; `model-audited` on paper for the historical $37/19$ counting proof (§2). [`lean/FourAP/SlopeMinusThree.lean`](../lean/FourAP/SlopeMinusThree.lean) compiles `0 sorry` proofs (`[propext, Classical.choice, Quot.sound]`, checked in [`lean/Verify.lean`](../lean/Verify.lean)) of the group-level $25/13$ (§4), $41/21$, and $47/24$ entropy bounds (§1) as well as the two-step Tao–Vu cascades (§3). The standalone exact-rational Shannon LP verifier [`verifiers/verify_25_over_13_exact_shannon.py`](../verifiers/verify_25_over_13_exact_shannon.py) (requiring NumPy/SciPy for the HiGHS LP solve, then checking in exact `Fraction` arithmetic; not invoked by `run_all.py`) independently confirms exact normalized equality (0 violations across all 2,139 $\mathbb Z$-flats). Their priority and optimality remain open.

**Group-level bounds (three input slopes $\{0, \infty, 1\}$).** Let $A, B$ be finitely supported random variables in an arbitrary abelian group $(G, +)$, and put $M_{A,B} = \max\{H(A), H(B), H(A+B)\}$:
1. **Every abelian group ($A + 3B$):**
   $$12\,H(A,B) + H(A+3B) \le 9\,H(A) + 7\,H(B) + 9\,H(A+B) \le 25\,M_{A,B}, \qquad H(A+3B) \le \frac{25}{13} M_{A,B} \quad (\text{`lean-compiled`, §4}),$$
   strictly sharpening both the on-paper $37/19$ counting bound (§2, since $25/13 \approx 1.9231 < 37/19 \approx 1.9474$) and the earlier `lean-compiled` $41/21$ bound ($20\,H(A,B) + H(A+3B) \le 14\,H(A) + 14\,H(B) + 13\,H(A+B)$, §1).
2. **Abelian groups without $2$-torsion (output slope $-3$, i.e. $X - 3Y = (X+Y) + 4(-Y)$):** Whenever $g \mapsto 2g$ is injective in $G$ and $M = \max\{H(X), H(Y), H(X+Y)\}$, setting $(A, B) = (X+Y, -Y)$ gives
   $$23\,H(X,Y) + H(X - 3Y) \le 15\,H(X) + 16\,H(Y) + 16\,H(X+Y), \qquad H(X - 3Y) \le \frac{47}{24} M \quad (\text{`lean-compiled`, §1}),$$
   sharpening the two-step $51/26$ bound (§3) uniformly across **every prime $p \ge 5$ and every $n \ge 1$** on $\mathbb F_p^n$.

**Corollary over $\mathbb F_{11}^n$ (three input slopes $\{0, \infty, 1\}$, output slope $-3$).** For jointly distributed $X,Y$ in $\mathbb F_{11}^n$ ($n \ge 0$) with $M = \max\{H(X), H(Y), H(X+Y)\}$, setting $(A, B) = (-Y, X+Y)$ permutes the three input entropies and satisfies $A + 3B = 3X + 2Y = 3(X - 3Y)$ in characteristic $11$, yielding
$$12\,H(X,Y) + H(X - 3Y) \le 9\,H(X) + 9\,H(Y) + 7\,H(X+Y), \qquad H(X - 3Y) \le \frac{25}{13} M \quad (\text{`lean-compiled`, §4}),$$
superseding both $37/19$ (counting, §2) and $41/21$ (`lean-compiled`, §§1 & 3).
For the progression coordinates $(P,D)$ of [C02](C02-prime-sd-dichotomy.md), setting $X=P$, $Y=P+2D$ gives $X+Y=2(P+D)$ and $X-3Y=-2(P+3D)$ (all unit scalar multiples), so $\sigma(11, n) \le 25/13$ (`lean-compiled`, `FourAP.four_ap_max_upper_twenty_five_eleven`) holds at $p = 11$, alongside $\sigma(p, n) \le 47/24$ (`lean-compiled`) for all primes $p \ge 5$.

## 1. Extracting a constant with Tao's entropy inequalities

Work in an abelian group with finitely supported $A,B$. Write $a=H(A)$, $b=H(B)$, $h=H(A+B)$, $j=H(A,B)$ and $T=A+3B$. Joint laws may have arbitrary dependence. We show

$$
H(T)+20j\le 14a+14b+13h.
$$

**Prepare a conditional copy.** Given $B$, draw $C$ independently of $A$ with the law of $A$ given $B$. In each fibre $C=c$, draw $W$ with the conditional law of $B$ independently of the entire pair $(A,B)$. Write $H_c$ and $I_c$ for entropy and mutual information in this fibre. Set $d_c=H_c(W-B)-H_c(B)$ and $\bar d=\mathbb E_c d_c$. The first inequality in Tao's Lemma 2.2 for the pair $(B,C)$ gives $H(B-W\mid C)\le 2h+a+2b-2j$, since $(C,B)$ has the law of $(A,B)$. Subtracting $H(B\mid C)=j-a$ gives

$$
\bar d\le 2h+2a+2b-3j.
$$

Here is a direct check of this use of the lemma. The pair $(C+B,C+W)$ determines $B-W$ and has entropy at most $2h$. Given $(B,W)$ it retains entropy $H(C\mid B,W)$, so $H(B-W)\le 2h-H(C\mid B,W)$. Conditional independence of $B,W$ over $C$ gives $H(C,B,W)=2j-a$, and $H(B,W)\le2b$. This proves the displayed estimate, using $H(B-W\mid C)\le H(B-W)$. [Tao, Lemma 2.2](https://arxiv.org/html/2511.15135v1#S2)

**Control the triple in a fibre.** For integer $m$, set $g_c(m)=H_c(W-mB)-H_c(B)$. Then $g_c(1)=d_c$ and $g_c(3)\le5d_c$. For completeness, take $W'$ to be another independent draw from the fibre law of $B$. The pair $(W-rB-W',W'-sB)$ determines $W-(r+s)B$, and given $W,B$ its entropy is $H_c(W')$. Also
$H_c(W-rB-W')\le H_c(W-rB)+H_c(W-W')-H_c(W)$ by entropy submodularity for independent summands. The latter inequality follows from data processing: adding the independent $-rB$ can only decrease the information that $W-W'$ carries about $W'$. Combining the two inequalities gives $g_c(r+s)\le g_c(r)+g_c(s)+d_c$. Apply this first to $1+1$ and then to $2+1$. [Tao, Proposition 2.1(iii)](https://arxiv.org/html/2511.15135v1#S2)

**Restore the coupled target.** Inside each fibre, the following bounds retain the dependence between $A$ and $B$.

$$
\begin{aligned}
H_c(A+W)&\le H_c(A+B)+d_c+I_c(A;B),\\
H_c(A+3B)&\le H_c(A+W)+g_c(3).
\end{aligned}
$$

For the first, $(A+B,W-B)$ determines $A+W$. Its residual entropy given $A+W$ is at least its entropy given $(A,W)$, which is $H_c(B\mid A)$. For the second, $(A+W,3B-W)$ determines $A+3B$ and retains entropy $H_c(W)$ given $(A,B)$. Subtract these residual entropies from the respective subadditivity bounds.

Averaging gives $H(T\mid C)\le h+6\bar d+I(A;B\mid C)$. The Markov chain $A$–$B$–$C$ gives $I(A;B\mid C)=I(A;B)-I(A;C)\le I(A;B)$. Also $I(T;C)\le I(A,B;C)=I(B;C)=I(A;B)$. Thus

$$
H(T)\le h+6\bar d+2I(A;B)
       \le 14a+14b+13h-20j.
$$

Since $j\ge H(T)$, this gives $21H(T)\le14a+14b+13h$ and the promised $41/21$ bound (`FourAP.add_three_nsmul_ent_le`).

**From $A+3B$ to $A+4B=X-3Y$ without $2$-torsion ($47/24 < 51/26$).** When $g \mapsto 2g$ is injective in $G$, the pair $(W - 2W',\, 2W' - 4B)$ sums to $W - 4B$, determines $W'$ given $(W, B)$ via injectivity of doubling, and has marginals distributed as $W - 2B$ and $2(W' - 2B)$, giving $g_c(4) \le 2 g_c(2) \le 6 d_c$. Replacing $g_c(3)$ by $g_c(4)$ in the restoration step yields $H(A + 4B) + 23j \le 16a + 16b + 15h$. Setting $(A, B) = (X+Y, -Y)$ (so $A+B=X$ and $A+4B=X-3Y$) proves $23 H(X,Y) + H(X-3Y) \le 15 H(X) + 16 H(Y) + 16 H(X+Y)$ and $24 H(X-3Y) \le 47 M$ (`FourAP.slope_minus_three_forty_seven_of_two_nsmul_inj`).

**Where a literal reading needs care.** Tao states the sum–difference theorem over $\mathbb Q$. In §3.6, the entropy of an independent-copy target appears immediately before comparison with a bound on the original coupled target. One can supply the comparison conditionally on $Z$: take $Y'$ independent of $(X,Y)$ in each fibre with the marginal law of $Y$. For $s=-3$,

$$
H(X+sY\mid Z)\le H(X+sY'\mid Z)+H(Y-Y'\mid Z)-H(Y\mid Z).
$$

The pair $(X+sY',s(Y-Y'))$ determines $X+sY$ and retains entropy $H(Y'\mid Z)$ given $(X,Y,Z)$, since $s$ is invertible. The extra term is the conditional self-difference entropy controlled in Tao's Corollary 3.10. There is a separate wording issue in (2.3): independence of the intermediary from the endpoints' *difference* alone is insufficient. Taking all three variables equal and nonconstant makes its two sides $0$ and $-H(X)$. Independence from the *pair* suffices by the same residual-entropy argument. The fresh copies above have this stronger independence. [Tao, equations (2.3), (3.18) and §3.6](https://arxiv.org/html/2511.15135v1)

## 2. A counting proof of $37/19$

Let $E$ be a finite, nonempty set of pairs in an abelian group for which the outputs $a+3b$ are distinct. Suppose each of the two coordinate projections and the restricted sumset $S=\{a+b:(a,b)\in E\}$ have size at most $N$. Put $c=|E|/N^2$. We show $|E|\le K N^{2-1/19}$ for an absolute constant $K$. All implicit constants below are absolute.

View $E$ as a bipartite graph and pad the right side to $N$ vertices with isolated vertices. Discard rows of degree below $cN/2$. The surviving row set $A_0$ retains at least $cN^2/2$ edges. Its density $d$ against the padded right side satisfies $d\ge c/2$ and $d|A_0|\ge cN/2$.

1. Apply Fox–Sudakov Lemma 5.1 with $\epsilon=c/128$. It gives $U\subseteq A_0$ of size at least $cN/4$. At most $\epsilon |U|^2$ ordered pairs in $U$ have fewer than $\epsilon d^2N/2\ge c^3N/1024$ common neighbors. Call pairs with fewer than $c^3N/1024$ common neighbors bad. Keep the rows $A'\subseteq U$ with at most $c|U|/64$ bad partners. At least half of $U$ remains. [Fox and Sudakov, Lemma 5.1](https://arxiv.org/html/0909.3271v2#S5)

2. Keep the columns $B'$ with at least $c|A'|/8$ neighbors in $A'$. For every $(a,b)\in A'\times B'$, at least $c|A'|/8-c|U|/64\ge 3c|U|/64$ neighbors $a_1$ of $b$ are good partners of $a$. Each gives at least $c^3N/1024$ choices of common neighbor $b_1$. Thus there are $\gg c^5N^2$ walks $a,b_1,a_1,b$. Their three edge sums $s_1,s_2,s_3$ determine $a+b=s_1-s_2+s_3$. For fixed endpoints, the triple recovers $b_1$ and $a_1$ in turn. Selecting one pair of endpoints per possible $a+b$ gives disjoint sets of triples in $S^3$, hence $|A'+B'|\ll Nc^{-5}$.

3. There are at most $cN|A'|/8$ edges from $A'$ to columns outside $B'$. Every row in $A'$ originally had degree at least $cN/2$. Consequently at least half the rows retain at least $cN/4$ neighbors in $B'$. Call those rows $A''$. Then $|A''|\ge cN/16$ and $|A''+B'|/|A''|\ll c^{-6}$.

4. Plünnecke's inequality gives a nonempty $Z\subseteq A''$ such that $|Z+B'+B'+B'|\ll c^{-18}|Z|$. The edges from $Z$ into $B'$ give at least $cN|Z|/4$ distinct values of $a+3b$ in this sumset. Cancelling $|Z|$ yields $N\ll c^{-19}$, equivalently $|E|\ll N^{2-1/19}$. [Petridis, Theorem 1.1](https://arxiv.org/html/1101.3507v3#S1)

To pass to entropy, take a rational joint law of $(A,B)$ and all pairs of words of length $t$ with this joint type, for $t$ a multiple of its denominator. All words with the target type of $A+3B$ occur, since coordinate permutations act transitively on a type class. Retain one pair per target word. With natural logarithms the input projection sizes are at most $\exp(tM)$, where $M=\max\{H(A),H(B),H(A+B)\}$. The retained edge count is at least $\exp(tH(A+3B))/(t+1)^{|\mathrm{supp}(A+3B)|}$. Apply the set bound with $N=\lceil\exp(tM)\rceil$, take logs, divide by $t$ and let $t$ tend to infinity. This removes the constant and the type polynomial for each fixed law. Continuity of finite-alphabet entropy extends the result to arbitrary joint laws, giving $H(A+3B)\le (37/19)M$. The substitution at the start proves the stated bound for every $n$.

The argument leaves open whether increasing $n$ improves on the scalar optimum and what the sharp uniform exponent is.

## 3. Kernel-checked two-step harmonic cascades ($41/21$ on $\mathbb F_{11}^n$ and $51/26$ for all $p\ge5$)

Both uniform $<2$ barriers admit two-step proofs directly from the selector-free abelian-group inequality `FourAP.tao_vu_sum_diff_ent_le` ($5H(U,V)+H(U-V)\le 4H(U)+4H(V)+3H(U+V)$ in [`lean/FourAP/PrimeSumDiffDichotomy.lean`](../lean/FourAP/PrimeSumDiffDichotomy.lean)), avoiding BSG, fibre conditioning, and method-of-types limits. These are compiled with `0 sorry` in [`lean/FourAP/SlopeMinusThree.lean`](../lean/FourAP/SlopeMinusThree.lean) and checked in [`lean/Verify.lean`](../lean/Verify.lean).

- **Characteristic $11$ ($41/21$ on $\mathbb F_{11}^n$, `slope_minus_three_eleven` / `four_ap_max_upper_eleven`):** Apply `tao_vu_sum_diff_ent_le` first to $(X+Y,-Y)$ (bijective with $(X,Y)$ in every abelian group; sum $X$, difference $X+2Y$) to obtain
  $$5H(X,Y)+H(X+2Y)\le 3H(X)+4H(Y)+4H(X+Y),$$
  and second to $(-X,2(X+Y))$ in any `ZMod 11`-module (bijective with $(X,Y)$ since $2\in\mathbb F_{11}^\times$; sum $X+2Y$, difference $-3X-2Y=8(X-3Y)$ since $8\cdot(-3)=-24\equiv -2\pmod{11}$ and $8\in\mathbb F_{11}^\times$) to obtain
  $$5H(X,Y)+H(X-3Y)\le 4H(X)+4H(X+Y)+3H(X+2Y).$$
  Adding $3$ times the first inequality to the second cancels $3H(X+2Y)$ and yields
  $$20H(X,Y)+H(X-3Y)\le 13H(X)+12H(Y)+16H(X+Y),$$
  hence $21H(X-3Y)\le 13H(X)+12H(Y)+16H(X+Y)\le 41M$ (and $21H(P+3D)\le 13H(P)+16H(P+D)+12H(P+2D)\le 41M$ in 4-AP coordinates).

- **All primes $p\ge5$ ($51/26$ on $\mathbb F_p^n$, `slope_minus_three_prime_ge_five` / `four_ap_max_upper_prime_ge_five`):** In any abelian group where $g\mapsto 2g$ is injective, applying `tao_vu_sum_diff_ent_le` to $(X,Y)$ and to $(X-Y,2Y)$ (sum $X+Y$, difference $X-3Y$) and taking $4\times(1)+(2)$ eliminates $4H(X-Y)$ to give
  $$25H(X,Y)+H(X-3Y)\le 16H(X)+20H(Y)+15H(X+Y),$$
  hence $26H(X-3Y)\le 51M$ and $\sigma(p,n)\le 51/26<2$ uniformly for every prime $p\ge5$ and every $n\ge1$.

## 4. Unconditional selector-free $25/13$ bound over every abelian group

On the 4-variable conditional-copy space $q_2 = (C, B, W_1, W_2)$ where $(C, B) \stackrel{d}{=} (A, B)$ and $(B, W_1, W_2)$ are three conditionally i.i.d. draws of $B$ given $C$ (with $S_3$ permutation invariance in $(B, W_1, W_2)$ fixing $C$, total entropy $H(B, C, W_1, W_2) = 3j - 2a$, and pairwise-copy entropy $H(B, C, W_i) = 2j - a$), combining 15 explicit integer-weight Shannon subadditivity and submodularity inequalities (weights $1, 8, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1$, all using only integer $\mathbb Z$-module bijections without division) eliminates all 14 intermediate observables and yields
$$12\,H(A, B) + H(A + 3B) \le 9\,H(A) + 7\,H(B) + 9\,H(A + B)$$
(`FourAP.add_three_nsmul_weighted_twenty_five_ent_le`), hence
$$13\,H(A + 3B) \le 9\,H(A) + 7\,H(B) + 9\,H(A + B) \le 25\,\max\{H(A), H(B), H(A + B)\}$$
(`FourAP.add_three_nsmul_twenty_five_thirteen_ent_le` and `FourAP.add_three_nsmul_max_twenty_five_thirteen_ent_le`). Independently, the standalone exact-rational LP verifier [`verifiers/verify_25_over_13_exact_shannon.py`](../verifiers/verify_25_over_13_exact_shannon.py) certifies the same weighted inequality over the 5-variable Markov/copy tree $(A, B, C, W, W')$ across all 2,139 $\mathbb Z$-flats, while the Lean formalization gives a direct 15-inequality derivation entirely on the 4-variable $S_3$-symmetric space $(C, B, W_1, W_2)$.

In any `ZMod 11`-module (in particular $\mathbb F_{11}^n$ for every $n \ge 0$), substituting $(A, B) = (-Y, X + Y)$ yields
$$12\,H(X, Y) + H(X - 3Y) \le 9\,H(X) + 9\,H(Y) + 7\,H(X + Y), \qquad 13\,H(X - 3Y) \le 25\,\max\{H(X), H(Y), H(X + Y)\}$$
(`FourAP.slope_minus_three_weighted_twenty_five_mod_eleven` and `FourAP.slope_minus_three_max_twenty_five_mod_eleven`) and, in 4-AP coordinates,
$$13\,H(X + 3D) \le 25\,\max\{H(X), H(X + D), H(X + 2D)\}$$
(`FourAP.four_ap_max_upper_twenty_five_eleven`). All six theorems are compiled with `0 sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` in [`lean/FourAP/SlopeMinusThree.lean`](../lean/FourAP/SlopeMinusThree.lean) and verified in [`lean/Verify.lean`](../lean/Verify.lean).
