# Lean 4 Formalization (`C01`, `C02`, `C04b`, and `p = 5` 4-AP Asymptotic Subrank)

Machine-checked Lean 4 proofs (`0 sorry`, `autoImplicit = false`, standard kernel axioms `[propext, Classical.choice, Quot.sound]`) for Claims `C01`, `C02`, the uniform `< 2` entropy bounds of `C04b`, and the `p = 5` unit 4-AP asymptotic subrank theorem in `Aargau/four-ap-workspace`.

## Toolchain & Mathlib Pin

- **Lean 4:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain))
- **Mathlib4:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` ([`lake-manifest.json`](lake-manifest.json))

## Modules & Verified Theorems

1. [`FourAP/LinearRankSurcharge.lean`](FourAP/LinearRankSurcharge.lean) — **Claim `C01` (Linear-Law Rank-Surcharge Theorem)**
   - `FourAP.linear_rank_surcharge_nec`: For any field `F`, finite-dimensional `F`-vector space `V`, `3 ≤ k`, injective slopes `α : Fin k → F`, `W : Submodule F (V × V)`, and `m : Fin k`,
     $$\mathrm{finrank}_F W + (k - 3)\mathrm{finrank}_F \pi_{\alpha_m}(W) \le \sum_{j \ne m} \mathrm{finrank}_F \pi_{\alpha_j}(W).$$
   - `FourAP.linear_rank_surcharge_iff`: Full necessity and constructive coordinate-block sufficiency in `(Fin n → F) × (Fin n → F)`.
   - `FourAP.projective_all_ones_impossible_at_card_add_one`: Sharp failure of projective sufficiency at `k = |F| + 1`, `h = n = 1` over any finite field `F` *(general projective necessity for `k ≤ q + 1` and sufficiency for `k ≤ q` in `claims/C01-linear-rank-surcharge.md` remain `model-audited` on paper)*.

2. [`FourAP/PrimeSumDiffDichotomy.lean`](FourAP/PrimeSumDiffDichotomy.lean) — **Claim `C02` (Harmonic vs. Non-Harmonic Prime Sum–Difference Dichotomy on `𝔽_p^n`)**
   - `FourAP.ent`, `FourAP.ent_cond_comp_le`, `FourAP.ent_pair_le`, `FourAP.ent_comp_le`: Discrete Shannon entropy and conditional data-processing / strong subadditivity on finite probability spaces.
   - `FourAP.tao_vu_sum_diff_ent_le` & `FourAP.sum_diff_six_ent_le`: Selector-free 3-stage conditionally independent fiber-product proof of
     $$5\,H(U, V) + H(U - V) \le 4\,H(U) + 4\,H(V) + 3\,H(U + V)$$
     and $6\,H(U - V) \le 4\,H(U) + 4\,H(V) + 3\,H(U + V)$ on every `[AddCommGroup G] [DecidableEq G]` (Tao & Vu, *Deleted Scenes*, Prop. 3.6; Lau & Nair, `arXiv:2312.11017`, Theorem 5 & Corollary 3).
   - `FourAP.four_ap_upper_mod_five`, `FourAP.four_ap_upper_five`, `FourAP.four_ap_upper_mod_seven`, `FourAP.four_ap_upper_seven`: Harmonic prime `11/6` upper bounds for all `n : ℕ` on `Fin n → ZMod 5` and `Fin n → ZMod 7` (and arbitrary `ZMod 5`- / `ZMod 7`-modules).
   - `FourAP.four_ap_lower_ge_eleven_zmod` & `FourAP.four_ap_lower_ge_eleven`: Explicit 7-point hexagonal-shell 4-AP distribution proving the strict `> 11/6` lower bound with exact equal positive source entropies `H(X) = H(X + D) = H(X + 2 • D) > 0` on `Fin n → ZMod p` for every `p ≥ 11` and `n ≥ 1`.

3. [`FourAP/SlopeMinusThree.lean`](FourAP/SlopeMinusThree.lean) — **Claim `C04b` (Dimension-Independent `< 2` Upper Bounds for Slope `-3` and 4-APs)**
   - `FourAP.slope_minus_three_weighted_of_two_nsmul_inj` & `FourAP.slope_minus_three_of_two_nsmul_inj`: Two-step application of `tao_vu_sum_diff_ent_le` to `(X, Y)` and `(X - Y, 2 • Y)` proving
     $$25\,H(X, Y) + H(X - 3 \bullet Y) \le 16\,H(X) + 20\,H(Y) + 15\,H(X + Y)$$
     in any `2`-torsion-free `[AddCommGroup G] [DecidableEq G]`.
   - `FourAP.add_three_nsmul_weighted_ent_le` & `FourAP.add_three_nsmul_ent_le`: Group-level **`41/21`** inequality $20\,H(A,B) + H(A + 3 \bullet B) \le 14\,H(A) + 14\,H(B) + 13\,H(A+B)$ in every `[AddCommGroup G] [DecidableEq G]`.
   - `FourAP.slope_minus_three_weighted_forty_seven_of_two_nsmul_inj`, `FourAP.slope_minus_three_forty_seven_of_two_nsmul_inj`, `FourAP.slope_minus_three_forty_seven_prime_ge_five`, `FourAP.four_ap_upper_forty_seven_prime_ge_five`, `FourAP.four_ap_max_upper_forty_seven_prime_ge_five`: Sharpened **`47/24 < 51/26 < 2`** upper bounds ($23\,H(X,Y) + H(X - 3 \bullet Y) \le 15\,H(X) + 16\,H(Y) + 16\,H(X+Y)$) in every `2`-torsion-free abelian group and on `Fin n → ZMod p` for every prime `p ≥ 5` and all `n : ℕ` (alongside the two-step `51/26` bounds).
   - `FourAP.slope_minus_three_weighted_mod_eleven`, `FourAP.slope_minus_three_eleven`, `FourAP.slope_minus_three_max_eleven`, `FourAP.four_ap_upper_eleven`, `FourAP.four_ap_max_upper_eleven`: Sharpened **`41/21 < 2`** upper bounds on `Fin n → ZMod 11` (and arbitrary `ZMod 11`-modules) for every `n : ℕ` *(the sharper `37/19` counting bound in `claims/C04b-slope-minus-three.md` §2 remains `model-audited` on paper)*.

4. [`FourAP/SubrankFive/`](FourAP/SubrankFive/) — **Unconditional AVZ Theorem 3 (`∀ k ≥ 2`) & Unit 4-AP Asymptotic Subrank `5` in Characteristic `5`** (`lean-compiled`, unconditional, `0 sorry`, standard axioms)
   - [`PhiFive.lean`](FourAP/SubrankFive/PhiFive.lean): Pure-kernel `decide` verification (zero `native_decide`) of `card_sliceEightFive` (`85`), `card_phiFive` (`79`), `momentFive_eq_zero_of_sum_lt_eight` (`M₅(i) = 0` for `∑ i_j < 8`), and `pair_collision_card_le_281` (`≤ 281` across all 12 ordered off-diagonal leg pairs).
   - [`CertificateFive.lean`](FourAP/SubrankFive/CertificateFive.lean): Exact rational verification `pWitFive_uniform_and_collision` (`c = 199/15600`, uniform marginals `1/5`, `5 * 9 * c < 1`, `5 * 281² * c³ < 1`), compact-simplex existence of a maximum-entropy uniform-marginal law `P*`, Rényi collision lower bound, non-vacuity guard, and `exists_optimal_law_discharging_avz_five` across all rank-`2` and rank-`1` AVZ collision relations.
   - [`TypesAndBehrend.lean`](FourAP/SubrankFive/TypesAndBehrend.lean): Hypergraph subrank definitions, `sSup` fidelity/attainment (`hypergraphSubrank_bddAbove`, `exists_isInducedMatching_card_eq_hypergraphSubrank`, `asympHypergraphSubrank_bddAbove`), Fekete limit `hypergraphSubrank_tendsto_asympHypergraphSubrank`, `Relation.EqvGen` connected-component pruning (`exists_isInducedMatching_of_coord_filter`), fixed-dimension-`L` Behrend `m`-average-free sets (`exists_avgFree_finset`), multinomial method-of-types bounds (`card_typeClass_le_two_rpow_entBits`, `two_rpow_entBits_le_poly_mul_card_typeClass`), empirical `N`-types `approxType`/`approxProb`, and compactness coupling perturbation (`eventually_coupling_entBits_le_of_approxProb`).
   - [`AVZGeneral.lean`](FourAP/SubrankFive/AVZGeneral.lean): Unconditional proof of `FourAP.avzTheorem3General : FourAP.AVZTheorem3General` (`∀ k ≥ 2`), combining the `k = 2` matching base case, rational-to-`ZMod M` rank transfer, random modular hashing over Bertrand primes `M ∈ (K, 2K]` with kernel counting, connected-component pruning, and the `N → ∞`, `L → ∞`, `δ → 0⁺` limit assembly.
   - [`LiftFive.lean`](FourAP/SubrankFive/LiftFive.lean): Unconditional `FourAP.avzTheorem3PhiFive : FourAP.AVZTheorem3PhiFive` (via `avzTheorem3General_implies_phiFive`), `tensorSubrank` fidelity/attainment (`tensorSubrank_bddAbove`, `exists_tensorRestrictsTo_eq_tensorSubrank`), Vandermonde basis change over arbitrary `[Field K] [CharP K 5]`, `(4m + 1)⁴` degree-class pigeonhole lift, leg-`0` flattening upper bound `≤ 5^m`, and the unconditional headline theorem `FourAP.four_ap_asymp_subrank_five`.

5. [`Verify.lean`](Verify.lean) — Type-ascription and `#guard_msgs`-locked `#print axioms` audit script (45 guarded declarations, including `avzTheorem3General`, `avzTheorem3PhiFive`, and unconditional `four_ap_asymp_subrank_five`).

## Specification Audit Status

Kernel compilation (`0 sorry`, standard axioms) guarantees proof soundness relative to the written Lean declarations; theorem statements additionally require specification review:

- **`FourAP/SubrankFive/` (`p = 5` subrank):** Cross-model specification review by `Claude Mythos` (`AVZTheorem3General` / `AVZTheorem3PhiFive` non-vacuity and `sSup` fidelity) plus two independent blind audits (`ChatGPT Astra` against *Electron. J. Combin.* **27**(3), 2020, P3.12, Theorem 3 on frozen `SpecCheckP5.lean`, and blind `Claude Mythos` against `arXiv:1905.03148v1` Theorem 1.3 on `main` @ `1badea8`). Human specification sign-off pending.
- **`FourAP/SlopeMinusThree.lean` (`C04b`):** Independent Lean statement and build audits by `ChatGPT Astra` and blind `Claude Mythos` (`2026-12-05`). Human specification sign-off pending.
- **`FourAP/LinearRankSurcharge.lean` (`C01`) & `FourAP/PrimeSumDiffDichotomy.lean` (`C02`):** Dedicated independent specification review of the Lean theorem declarations and human specification sign-off remain pending.

## Reproduction

From `lean/`:

```powershell
# If fetching precompiled Mathlib oleans fresh:
lake exe cache get

# Build the library:
lake build

# Verify exact theorem types and kernel axioms:
lake env lean Verify.lean
```
