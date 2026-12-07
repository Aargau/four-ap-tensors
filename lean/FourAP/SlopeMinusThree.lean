import FourAP.PrimeSumDiffDichotomy

set_option autoImplicit false

/-!
# C04b — Uniform Dimension-Independent Upper Bounds for Slope `-3` (`25/13`, `47/24`, `51/26`, and `41/21`)

Formalizes uniform `< 2` entropy upper bounds for slope `-3` (`X - 3 • Y`) and four-term arithmetic
progressions `(X, X + D, X + 2 • D, X + 3 • D)` directly from `FourAP.tao_vu_sum_diff_ent_le`
(`claims/C04b-slope-minus-three.md`):

1. **Characteristic-free `2`-torsion-free bound (`51/26 < 2`)**:
   In any abelian group `G` where `g ↦ 2 • g` is injective, applying `tao_vu_sum_diff_ent_le`
   to `(X, Y)` and `(X - Y, 2 • Y)` yields
   `25 * H(X, Y) + H(X - 3 • Y) ≤ 16 * H(X) + 20 * H(Y) + 15 * H(X + Y)`,
   hence `26 * H(X - 3 • Y) ≤ 16 * H(X) + 20 * H(Y) + 15 * H(X + Y) ≤ 51 * M`.
   In particular, for **every prime `p ≥ 5`** and **every `n : ℕ`** on `𝔽_p^n = (Fin n → ZMod p)`,
   `26 * H(X + 3 • D) ≤ 16 * H(X) + 15 * H(X + D) + 20 * H(X + 2 • D) ≤ 51 * M`.

2. **Sharpened characteristic-`11` bound (`41/21 < 2`)**:
   In any `ZMod 11`-module `M` (in particular `𝔽_11^n = (Fin n → ZMod 11)` for every `n : ℕ`),
   applying `tao_vu_sum_diff_ent_le` to `(X + Y, -Y)` and `(-X, 2 • (X + Y))` and using
   `-3 • X - 2 • Y = 8 • (X - 3 • Y)` in characteristic `11` yields
   `20 * H(X, Y) + H(X - 3 • Y) ≤ 13 * H(X) + 12 * H(Y) + 16 * H(X + Y)`,
   hence `21 * H(X - 3 • Y) ≤ 13 * H(X) + 12 * H(Y) + 16 * H(X + Y) ≤ 41 * M`, and in 4-AP form
   `21 * H(X + 3 • D) ≤ 13 * H(X) + 16 * H(X + D) + 12 * H(X + 2 • D) ≤ 41 * M`.

3. **Group-level `41/21` (`A + 3 • B`) and `2`-torsion-free `47/24 < 51/26` (`X - 3 • Y`) conditional-copy dilate bounds**:
   - In **every** abelian group `G`, `20 * H(A, B) + H(A + 3 • B) ≤ 14 * H(A) + 14 * H(B) + 13 * H(A + B)`
     (`add_three_nsmul_weighted_ent_le`), hence `21 * H(A + 3 • B) ≤ 41 * M_{A, B}` (`add_three_nsmul_ent_le`).
   - Whenever `g ↦ 2 • g` is injective in `G`, `23 * H(X, Y) + H(X - 3 • Y) ≤ 15 * H(X) + 16 * H(Y) + 16 * H(X + Y)`
     (`slope_minus_three_weighted_forty_seven_of_two_nsmul_inj`), sharpening `51/26` to **`47/24`** across every prime
     `p ≥ 5` and every `n : ℕ` on `𝔽_p^n` (`four_ap_max_upper_forty_seven_prime_ge_five`).

4. **Unconditional selector-free `25/13 < 37/19 < 41/21` bound (`A + 3 • B`) over every abelian group**:
   - In **every** abelian group `G` (using 15 integer-weight Shannon inequalities on the 4-variable conditional-copy
     space `q₂ = (C, B, W₁, W₂)` with `S₃` symmetry),
     `12 * H(A, B) + H(A + 3 • B) ≤ 9 * H(A) + 7 * H(B) + 9 * H(A + B)`
     (`add_three_nsmul_weighted_twenty_five_ent_le`), hence
     `13 * H(A + 3 • B) ≤ 9 * H(A) + 7 * H(B) + 9 * H(A + B) ≤ 25 * M_{A, B}`
     (`add_three_nsmul_twenty_five_thirteen_ent_le`, `add_three_nsmul_max_twenty_five_thirteen_ent_le`),
     and over `𝔽_11^n` for every `n : ℕ`, `13 * H(X + 3 • D) ≤ 25 * max(H(X), H(X + D), H(X + 2 • D))`
     (`four_ap_max_upper_twenty_five_eleven`).
-/

namespace FourAP

noncomputable section

private lemma two_nsmul_eq_smul' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (d : M) :
    (2 : ℕ) • d = (2 : R) • d := by
  rw [two_nsmul, ← one_add_one_eq_two, add_smul, one_smul]

private lemma three_nsmul_eq_smul' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (d : M) :
    (3 : ℕ) • d = (3 : R) • d := by
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  have h3R : (3 : R) = 2 + 1 := by norm_num
  rw [h3, h3R, add_nsmul, add_smul, one_nsmul, one_smul, two_nsmul_eq_smul' (R := R)]

private lemma smul_injective_of_left_inv' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {c c_inv : R} (hc : c_inv * c = 1) :
    Function.Injective (fun v : M => c • v) := by
  intro v₁ v₂ h
  have h' := congrArg (fun v : M => c_inv • v) h
  simpa [smul_smul, hc] using h'

private lemma two_nsmul_injective_of_prime_ge_three {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] :
    Function.Injective (fun v : M => (2 : ℕ) • v) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · have hinv : (((p + 1) / 2 : ℕ) : ZMod p) * (2 : ZMod p) = 1 := by
      have hmul : (p + 1) / 2 * 2 = p + 1 := by omega
      calc (((p + 1) / 2 : ℕ) : ZMod p) * (2 : ZMod p)
          = ((((p + 1) / 2) * 2 : ℕ) : ZMod p) := by push_cast; rfl
        _ = ((p + 1 : ℕ) : ZMod p) := by rw [hmul]
        _ = (p : ZMod p) + 1 := by push_cast; rfl
        _ = 1 := by rw [ZMod.natCast_self, zero_add]
    have hinj_smul : Function.Injective (fun v : M => (2 : ZMod p) • v) :=
      smul_injective_of_left_inv' hinv
    have heq : (fun v : M => (2 : ℕ) • v) = (fun v : M => (2 : ZMod p) • v) := by
      funext v
      exact two_nsmul_eq_smul' (R := ZMod p) v
    rw [heq]
    exact hinj_smul

/-! ## Section 1: Characteristic-Free `51/26` Bound (`2`-Torsion-Free Abelian Groups & All `p ≥ 5`) -/

section AllPrimesGeFive

/-- **Weighted `2`-torsion-free slope `-3` inequality**:
In any abelian group `G` where `g ↦ 2 • g` is injective,
`25 * H(X, Y) + H(X - 3 • Y) ≤ 16 * H(X) + 20 * H(Y) + 15 * H(X + Y)`. -/
theorem slope_minus_three_weighted_of_two_nsmul_inj {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → G) :
    25 * ent w (fun ω => (X ω, Y ω)) + ent w (fun ω => X ω - 3 • Y ω) ≤
      16 * ent w X + 20 * ent w Y + 15 * ent w (fun ω => X ω + Y ω) := by
  have h1 := tao_vu_sum_diff_ent_le hw X Y
  let U' : Ω → G := fun ω => X ω - Y ω
  let V' : Ω → G := fun ω => (2 : ℕ) • Y ω
  have h2_tv := tao_vu_sum_diff_ent_le hw U' V'
  have hinj_pair : Function.Injective (fun q : G × G => (q.1 - q.2, (2 : ℕ) • q.2)) := by
    intro q₁ q₂ hq
    rcases Prod.ext_iff.mp hq with ⟨hsub, h2y⟩
    dsimp only at hsub h2y
    have hy : q₁.2 = q₂.2 := h2 h2y
    rw [hy] at hsub
    exact Prod.ext (sub_left_inj.mp hsub) hy
  have hpair : ent w (fun ω => (U' ω, V' ω)) = ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_injective w (fun ω => (X ω, Y ω)) hinj_pair
  have hV' : ent w V' = ent w Y := ent_comp_injective w Y h2
  have hsum : (fun ω => U' ω + V' ω) = (fun ω => X ω + Y ω) := by
    funext ω
    change (X ω - Y ω) + (2 : ℕ) • Y ω = X ω + Y ω
    abel
  have hdiff : (fun ω => U' ω - V' ω) = (fun ω => X ω - 3 • Y ω) := by
    funext ω
    change (X ω - Y ω) - (2 : ℕ) • Y ω = X ω - 3 • Y ω
    abel
  rw [hpair, hV', hsum, hdiff] at h2_tv
  linarith

/-- **`51/26` slope `-3` inequality** in any abelian group `G` where `g ↦ 2 • g` is injective:
`26 * H(X - 3 • Y) ≤ 16 * H(X) + 20 * H(Y) + 15 * H(X + Y)`. -/
theorem slope_minus_three_of_two_nsmul_inj {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → G) :
    26 * ent w (fun ω => X ω - 3 • Y ω) ≤
      16 * ent w X + 20 * ent w Y + 15 * ent w (fun ω => X ω + Y ω) := by
  have hw_ineq := slope_minus_three_weighted_of_two_nsmul_inj h2 hw X Y
  have hle : ent w (fun ω => X ω - 3 • Y ω) ≤ ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_le hw (fun ω => (X ω, Y ω)) (fun q => q.1 - 3 • q.2)
  linarith

/-- **`51/26` slope `-3` inequality on `𝔽_p^n = (Fin n → ZMod p)` for every prime `p ≥ 5`**. -/
theorem slope_minus_three_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → (Fin n → ZMod p)) :
    26 * ent w (fun ω => X ω - 3 • Y ω) ≤
      16 * ent w X + 20 * ent w Y + 15 * ent w (fun ω => X ω + Y ω) :=
  slope_minus_three_of_two_nsmul_inj
    (two_nsmul_injective_of_prime_ge_three hp_prime (by omega : 3 ≤ p)) hw X Y

/-- **Weighted `51/26` 4-AP upper bound on `𝔽_p^n = (Fin n → ZMod p)` for every prime `p ≥ 5`**:
`26 * H(X + 3 • D) ≤ 16 * H(X) + 15 * H(X + D) + 20 * H(X + 2 • D)`. -/
theorem four_ap_upper_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    26 * ent w (fun ω => X ω + 3 • D ω) ≤
      16 * ent w X + 15 * ent w (fun ω => X ω + D ω) +
        20 * ent w (fun ω => X ω + 2 • D ω) := by
  have h2 : Function.Injective (fun v : Fin n → ZMod p => (2 : ℕ) • v) :=
    two_nsmul_injective_of_prime_ge_three hp_prime (by omega : 3 ≤ p)
  let Y : Ω → (Fin n → ZMod p) := fun ω => X ω + 2 • D ω
  have hmain := slope_minus_three_of_two_nsmul_inj h2 hw X Y
  have hsum_id : (fun ω => X ω + Y ω) = (fun ω => (2 : ℕ) • (X ω + D ω)) := by
    funext ω
    change X ω + (X ω + 2 • D ω) = (2 : ℕ) • (X ω + D ω)
    abel
  have hdiff_id : (fun ω => X ω - 3 • Y ω) = (fun ω => -((2 : ℕ) • (X ω + 3 • D ω))) := by
    funext ω
    change X ω - 3 • (X ω + 2 • D ω) = -((2 : ℕ) • (X ω + 3 • D ω))
    abel
  have hsum_ent : ent w (fun ω => X ω + Y ω) = ent w (fun ω => X ω + D ω) := by
    rw [hsum_id]
    exact ent_comp_injective w (fun ω => X ω + D ω) h2
  have hdiff_ent : ent w (fun ω => X ω - 3 • Y ω) = ent w (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective w (fun ω => X ω + 3 • D ω) (neg_injective.comp h2)
  rw [hsum_ent, hdiff_ent] at hmain
  linarith

/-- **Uniform `51/26` `max`-form 4-AP upper bound on `𝔽_p^n` for every prime `p ≥ 5` and all `n`**:
`26 * H(X + 3 • D) ≤ 51 * max(H(X), H(X + D), H(X + 2 • D))`. -/
theorem four_ap_max_upper_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    26 * ent w (fun ω => X ω + 3 • D ω) ≤
      51 * max (ent w X) (max (ent w (fun ω => X ω + D ω))
        (ent w (fun ω => X ω + 2 • D ω))) := by
  have hmain := four_ap_upper_prime_ge_five hp_prime hp5 n hw X D
  let Mmax := max (ent w X) (max (ent w (fun ω => X ω + D ω)) (ent w (fun ω => X ω + 2 • D ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => X ω + 2 • D ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end AllPrimesGeFive

/-! ## Section 2: Characteristic-`11` Sharpened `41/21` Bound (`ZMod 11`-Modules & `𝔽_11^n`) -/

section CharacteristicEleven

/-- **Weighted characteristic-`11` slope `-3` inequality** on any `ZMod 11`-module `M`:
`20 * H(X, Y) + H(X - 3 • Y) ≤ 13 * H(X) + 12 * H(Y) + 16 * H(X + Y)`. -/
theorem slope_minus_three_weighted_mod_eleven {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → M) :
    20 * ent w (fun ω => (X ω, Y ω)) + ent w (fun ω => X ω - 3 • Y ω) ≤
      13 * ent w X + 12 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) := by
  -- Step 1: Apply `tao_vu_sum_diff_ent_le` to `(X + Y, -Y)`
  let U₁ : Ω → M := fun ω => X ω + Y ω
  let V₁ : Ω → M := fun ω => -(Y ω)
  have htv₁ := tao_vu_sum_diff_ent_le hw U₁ V₁
  have hinj_pair₁ : Function.Injective (fun q : M × M => (q.1 + q.2, -q.2)) := by
    intro q₁ q₂ hq
    rcases Prod.ext_iff.mp hq with ⟨hadd, hneg⟩
    dsimp only at hadd hneg
    have hy : q₁.2 = q₂.2 := neg_injective hneg
    rw [hy] at hadd
    exact Prod.ext (add_right_cancel hadd) hy
  have hpair₁ : ent w (fun ω => (U₁ ω, V₁ ω)) = ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_injective w (fun ω => (X ω, Y ω)) hinj_pair₁
  have hV₁ : ent w V₁ = ent w Y := ent_comp_injective w Y neg_injective
  have hsum₁ : (fun ω => U₁ ω + V₁ ω) = X := by
    funext ω
    change (X ω + Y ω) + -(Y ω) = X ω
    abel
  have hdiff₁ : (fun ω => U₁ ω - V₁ ω) = (fun ω => X ω + 2 • Y ω) := by
    funext ω
    change (X ω + Y ω) - -(Y ω) = X ω + 2 • Y ω
    abel
  rw [hpair₁, hV₁, hsum₁, hdiff₁] at htv₁
  -- Step 2: Apply `tao_vu_sum_diff_ent_le` to `(-X, 2 • (X + Y))`
  let U₂ : Ω → M := fun ω => -(X ω)
  let V₂ : Ω → M := fun ω => (2 : ZMod 11) • (X ω + Y ω)
  have htv₂ := tao_vu_sum_diff_ent_le hw U₂ V₂
  have hinj2 : Function.Injective (fun v : M => (2 : ZMod 11) • v) :=
    smul_injective_of_left_inv' (c := (2 : ZMod 11)) (c_inv := (6 : ZMod 11)) (by decide)
  have hinj8 : Function.Injective (fun v : M => (8 : ZMod 11) • v) :=
    smul_injective_of_left_inv' (c := (8 : ZMod 11)) (c_inv := (7 : ZMod 11)) (by decide)
  have hinj_pair₂ :
      Function.Injective (fun q : M × M => (-q.1, (2 : ZMod 11) • (q.1 + q.2))) := by
    intro q₁ q₂ hq
    rcases Prod.ext_iff.mp hq with ⟨hneg, h2s⟩
    have hx : q₁.1 = q₂.1 := neg_injective hneg
    have hs : q₁.1 + q₁.2 = q₂.1 + q₂.2 := hinj2 h2s
    rw [hx] at hs
    exact Prod.ext hx (add_left_cancel hs)
  have hpair₂ : ent w (fun ω => (U₂ ω, V₂ ω)) = ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_injective w (fun ω => (X ω, Y ω)) hinj_pair₂
  have hU₂ : ent w U₂ = ent w X := ent_comp_injective w X neg_injective
  have hV₂ : ent w V₂ = ent w (fun ω => X ω + Y ω) :=
    ent_comp_injective w (fun ω => X ω + Y ω) hinj2
  have hsum₂ : (fun ω => U₂ ω + V₂ ω) = (fun ω => X ω + 2 • Y ω) := by
    funext ω
    change -(X ω) + (2 : ZMod 11) • (X ω + Y ω) = X ω + 2 • Y ω
    rw [← two_nsmul_eq_smul' (R := ZMod 11)]
    abel
  have hdiff₂_id :
      (fun ω => U₂ ω - V₂ ω) = (fun ω => (8 : ZMod 11) • (X ω - 3 • Y ω)) := by
    funext ω
    change -(X ω) - (2 : ZMod 11) • (X ω + Y ω) = (8 : ZMod 11) • (X ω - 3 • Y ω)
    rw [three_nsmul_eq_smul' (R := ZMod 11)]
    have lhs_eq :
        -(X ω) - (2 : ZMod 11) • (X ω + Y ω) =
          ((-1 : ZMod 11) + (-(2 : ZMod 11))) • X ω + (-(2 : ZMod 11)) • Y ω := by
      calc -(X ω) - (2 : ZMod 11) • (X ω + Y ω)
          = (-1 : ZMod 11) • X ω + (-(2 : ZMod 11)) • (X ω + Y ω) := by
              rw [neg_one_smul, neg_smul, sub_eq_add_neg]
        _ = ((-1 : ZMod 11) + (-(2 : ZMod 11))) • X ω + (-(2 : ZMod 11)) • Y ω := by
              rw [smul_add, ← add_assoc, ← add_smul]
    have rhs_eq :
        (8 : ZMod 11) • (X ω - (3 : ZMod 11) • Y ω) =
          (8 : ZMod 11) • X ω + ((8 : ZMod 11) * (-(3 : ZMod 11))) • Y ω := by
      rw [smul_sub, ← smul_smul, neg_smul, smul_neg, sub_eq_add_neg]
    rw [lhs_eq, rhs_eq]
    have hc1 : ((-1 : ZMod 11) + (-(2 : ZMod 11))) = (8 : ZMod 11) := by decide
    have hc2 : (-(2 : ZMod 11)) = (8 : ZMod 11) * (-(3 : ZMod 11)) := by decide
    rw [hc1, hc2]
  have hdiff₂ : ent w (fun ω => U₂ ω - V₂ ω) = ent w (fun ω => X ω - 3 • Y ω) := by
    rw [hdiff₂_id]
    exact ent_comp_injective w (fun ω => X ω - 3 • Y ω) hinj8
  rw [hpair₂, hU₂, hV₂, hsum₂, hdiff₂] at htv₂
  linarith

/-- **`41/21` slope `-3` inequality** on any `ZMod 11`-module `M`:
`21 * H(X - 3 • Y) ≤ 13 * H(X) + 12 * H(Y) + 16 * H(X + Y)`. -/
theorem slope_minus_three_mod_eleven {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → M) :
    21 * ent w (fun ω => X ω - 3 • Y ω) ≤
      13 * ent w X + 12 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) := by
  have hw_ineq := slope_minus_three_weighted_mod_eleven hw X Y
  have hle : ent w (fun ω => X ω - 3 • Y ω) ≤ ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_le hw (fun ω => (X ω, Y ω)) (fun q => q.1 - 3 • q.2)
  linarith

/-- **C04b (`41/21` weighted slope `-3` bound on `𝔽_11^n = (Fin n → ZMod 11)`)**:
`21 * H(X - 3 • Y) ≤ 13 * H(X) + 12 * H(Y) + 16 * H(X + Y)` for every `n : ℕ`. -/
theorem slope_minus_three_eleven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → (Fin n → ZMod 11)) :
    21 * ent w (fun ω => X ω - 3 • Y ω) ≤
      13 * ent w X + 12 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) :=
  slope_minus_three_mod_eleven hw X Y

/-- **C04b (`41/21` `max`-form slope `-3` bound on `𝔽_11^n = (Fin n → ZMod 11)`)**:
`21 * H(X - 3 • Y) ≤ 41 * max(H(X), H(Y), H(X + Y))` for every `n : ℕ`. -/
theorem slope_minus_three_max_eleven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → (Fin n → ZMod 11)) :
    21 * ent w (fun ω => X ω - 3 • Y ω) ≤
      41 * max (ent w X) (max (ent w Y) (ent w (fun ω => X ω + Y ω))) := by
  have hmain := slope_minus_three_eleven n hw X Y
  let Mmax := max (ent w X) (max (ent w Y) (ent w (fun ω => X ω + Y ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w Y ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => X ω + Y ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **C04b (`41/21` weighted 4-AP upper bound on `𝔽_11^n = (Fin n → ZMod 11)`)**:
`21 * H(X + 3 • D) ≤ 13 * H(X) + 16 * H(X + D) + 12 * H(X + 2 • D)` for every `n : ℕ`. -/
theorem four_ap_upper_eleven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod 11)) :
    21 * ent w (fun ω => X ω + 3 • D ω) ≤
      13 * ent w X + 16 * ent w (fun ω => X ω + D ω) +
        12 * ent w (fun ω => X ω + 2 • D ω) := by
  have h2_smul : Function.Injective (fun v : Fin n → ZMod 11 => (2 : ZMod 11) • v) :=
    smul_injective_of_left_inv' (c := (2 : ZMod 11)) (c_inv := (6 : ZMod 11)) (by decide)
  have h2 : Function.Injective (fun v : Fin n → ZMod 11 => (2 : ℕ) • v) := by
    have heq : (fun v : Fin n → ZMod 11 => (2 : ℕ) • v) =
        (fun v : Fin n → ZMod 11 => (2 : ZMod 11) • v) := by
      funext v
      exact two_nsmul_eq_smul' (R := ZMod 11) v
    rw [heq]
    exact h2_smul
  let Y : Ω → (Fin n → ZMod 11) := fun ω => X ω + 2 • D ω
  have hmain := slope_minus_three_eleven n hw X Y
  have hsum_id : (fun ω => X ω + Y ω) = (fun ω => (2 : ℕ) • (X ω + D ω)) := by
    funext ω
    change X ω + (X ω + 2 • D ω) = (2 : ℕ) • (X ω + D ω)
    abel
  have hdiff_id : (fun ω => X ω - 3 • Y ω) = (fun ω => -((2 : ℕ) • (X ω + 3 • D ω))) := by
    funext ω
    change X ω - 3 • (X ω + 2 • D ω) = -((2 : ℕ) • (X ω + 3 • D ω))
    abel
  have hsum_ent : ent w (fun ω => X ω + Y ω) = ent w (fun ω => X ω + D ω) := by
    rw [hsum_id]
    exact ent_comp_injective w (fun ω => X ω + D ω) h2
  have hdiff_ent : ent w (fun ω => X ω - 3 • Y ω) = ent w (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective w (fun ω => X ω + 3 • D ω) (neg_injective.comp h2)
  rw [hsum_ent, hdiff_ent] at hmain
  linarith

/-- **C04b (`41/21` `max`-form 4-AP upper bound on `𝔽_11^n = (Fin n → ZMod 11)`)**:
`21 * H(X + 3 • D) ≤ 41 * max(H(X), H(X + D), H(X + 2 • D))` for every `n : ℕ`. -/
theorem four_ap_max_upper_eleven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod 11)) :
    21 * ent w (fun ω => X ω + 3 • D ω) ≤
      41 * max (ent w X) (max (ent w (fun ω => X ω + D ω))
        (ent w (fun ω => X ω + 2 • D ω))) := by
  have hmain := four_ap_upper_eleven n hw X D
  let Mmax := max (ent w X) (max (ent w (fun ω => X ω + D ω)) (ent w (fun ω => X ω + 2 • D ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => X ω + 2 • D ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end CharacteristicEleven

/-! ## Section 3: Conditional-Copy Dilate Bounds (`41/21` for `A + 3•B` in All Abelian Groups & `47/24` for `X - 3•Y` Without `2`-Torsion) -/

section ConditionalCopyDilate

private lemma four_nsmul_eq_two_two {G : Type*} [AddCommGroup G] (g : G) :
    (4 : ℕ) • g = (2 : ℕ) • ((2 : ℕ) • g) := by
  rw [← mul_nsmul]

private lemma ent_eq_of_eq_on_support {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (X Y : Ω → α) (h : ∀ ω : Ω, p ω ≠ 0 → X ω = Y ω) :
    ent p X = ent p Y := by
  refine ent_eq_of_massOf_eq (fun a => ?_)
  unfold massOf
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hp0 : p ω = 0
  · simp [hp0]
  · rw [h ω hp0]

private lemma ent_le_of_det_on_support {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (Y : Ω → β)
    (hdet : ∀ ω₁ ω₂ : Ω, p ω₁ ≠ 0 → p ω₂ ≠ 0 → X ω₁ = X ω₂ → Y ω₁ = Y ω₂) :
    ent p Y ≤ ent p X := by
  have hex : ∃ ω₀ : Ω, p ω₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    have hsum := hp.sum_eq_one
    rw [Finset.sum_eq_zero (fun ω _ => hall ω)] at hsum
    exact one_ne_zero hsum.symm
  obtain ⟨ω₀, _⟩ := hex
  let g : α → β × α := fun a =>
    if h : ∃ ω : Ω, p ω ≠ 0 ∧ X ω = a then (Y (Classical.choose h), a) else (Y ω₀, a)
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ heq
    have h2 : (g a₁).2 = (g a₂).2 := congrArg Prod.snd heq
    dsimp only [g] at h2
    split_ifs at h2 <;> simpa using h2
  have hg_supp : ∀ ω : Ω, p ω ≠ 0 → (Y ω, X ω) = g (X ω) := by
    intro ω hω
    have hex_a : ∃ ω' : Ω, p ω' ≠ 0 ∧ X ω' = X ω := ⟨ω, hω, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hex_a]
    have hspec := Classical.choose_spec hex_a
    exact Prod.ext (hdet ω (Classical.choose hex_a) hω hspec.1 hspec.2.symm) rfl
  calc ent p Y ≤ ent p (fun ω => (Y ω, X ω)) := ent_le_ent_pair_left hp Y X
    _ = ent p (fun ω => g (X ω)) := ent_eq_of_eq_on_support _ _ hg_supp
    _ = ent p X := ent_comp_injective p X hg_inj

private lemma ent_cond_subadd {Ω α β γ : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ent p (fun ω => (X ω, Y ω, Z ω)) + ent p Z ≤
      ent p (fun ω => (X ω, Z ω)) + ent p (fun ω => (Y ω, Z ω)) := by
  have hcond := ent_cond_comp_le hp (fun ω => (X ω, Z ω)) Y Prod.snd
  have h1 : ent p (fun ω => ((X ω, Z ω), Y ω)) = ent p (fun ω => (X ω, Y ω, Z ω)) := by
    refine ent_comp_injective p (fun ω => (X ω, Y ω, Z ω))
      (f := fun t : α × β × γ => ((t.1, t.2.2), t.2.1)) ?_
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    rcases Prod.ext_iff.mp h with ⟨hxz, hy⟩
    rcases Prod.ext_iff.mp hxz with ⟨hx, hz⟩
    exact Prod.ext hx (Prod.ext hy hz)
  have h2 : ent p (fun ω => (Z ω, Y ω)) = ent p (fun ω => (Y ω, Z ω)) := by
    refine ent_comp_injective p (fun ω => (Y ω, Z ω)) (f := fun t : β × γ => (t.2, t.1)) ?_
    intro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
    rcases Prod.ext_iff.mp h with ⟨hc, hb⟩
    exact Prod.ext hb hc
  linarith

private lemma ent_pair_comm {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    ent p (fun ω => (X ω, Y ω)) = ent p (fun ω => (Y ω, X ω)) := by
  refine ent_comp_injective p (fun ω => (Y ω, X ω)) (f := fun t : β × α => (t.2, t.1)) ?_
  intro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
  exact Prod.ext hb ha

private lemma ent_comp_invol {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (σ : Ω → Ω) (hinv : ∀ z, σ (σ z) = z) (hp : ∀ z, p (σ z) = p z)
    (f : Ω → α) :
    ent p (fun z => f (σ z)) = ent p f := by
  refine ent_eq_of_massOf_eq (fun a => ?_)
  unfold massOf
  rw [Finset.sum_filter, Finset.sum_filter]
  let e : Ω ≃ Ω := ⟨σ, σ, hinv, hinv⟩
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  simp [e, hp z]

private lemma massOf_id_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (u : Ω) :
    massOf p id u = p u := by
  unfold massOf
  rw [Finset.sum_filter]
  rw [Fintype.sum_eq_single u (fun ω hne => by simp [hne])]
  simp

private lemma massOf_triple_12 {α : Type*} [Fintype α] [DecidableEq α]
    (r : (α × α) × α → ℝ) (u₁ u₂ : α) :
    massOf r (fun z => (z.1.2, z.2)) (u₁, u₂) = ∑ x₁ : α, r ((x₁, u₁), u₂) := by
  unfold massOf
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Fintype.sum_eq_single u₁ (fun x₂ hne => by
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp [Prod.ext_iff, hne])]
  rw [Fintype.sum_eq_single u₂ (fun y hne => by simp [Prod.ext_iff, hne])]
  simp

private lemma massOf_triple_20 {α : Type*} [Fintype α] [DecidableEq α]
    (r : (α × α) × α → ℝ) (u₁ u₂ : α) :
    massOf r (fun z => (z.2, z.1.1)) (u₁, u₂) = ∑ x₂ : α, r ((u₂, x₂), u₁) := by
  unfold massOf
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single u₂ (fun x₁ hne => by
    refine Finset.sum_eq_zero (fun x₂ _ => Finset.sum_eq_zero (fun y _ => ?_))
    simp [Prod.ext_iff, hne])]
  refine Finset.sum_congr rfl (fun x₂ _ => ?_)
  rw [Fintype.sum_eq_single u₁ (fun y hne => by simp [Prod.ext_iff, hne])]
  simp

private lemma massOf_triple_21 {α : Type*} [Fintype α] [DecidableEq α]
    (r : (α × α) × α → ℝ) (u₁ u₂ : α) :
    massOf r (fun z => (z.2, z.1.2)) (u₁, u₂) = ∑ x₁ : α, r ((x₁, u₂), u₁) := by
  unfold massOf
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Fintype.sum_eq_single u₂ (fun x₂ hne => by
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp [Prod.ext_iff, hne])]
  rw [Fintype.sum_eq_single u₁ (fun y hne => by simp [Prod.ext_iff, hne])]
  simp

private abbrev Ω₀D {G : Type*} (IA IB : Finset G) := ↥IA × ↥IB
private abbrev Ω₁D {G : Type*} (IA IB : Finset G) := Ω₀D IA IB × Ω₀D IA IB
private abbrev Ω₂D {G : Type*} (IA IB : Finset G) := Ω₁D IA IB × Ω₀D IA IB

set_option synthInstance.maxSize 512 in
/-- Core conditional-copy dilate engine on `[AddCommGroup G] [DecidableEq G]`:
constructs the conditional-copy laws `q₂ = (C, B, W₁, W₂)` and `p₂ = (A, B, C, W₁)` and proves both:
1. `20 * H(A, B) + H(A + 3 • B) ≤ 14 * H(A) + 14 * H(B) + 13 * H(A + B)` unconditionally;
2. `(Function.Injective (fun g : G => (2 : ℕ) • g)) →
    23 * H(A, B) + H(A + 4 • B) ≤ 16 * H(A) + 16 * H(B) + 15 * H(A + B)`. -/
private theorem dilate_three_and_four_core {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    (20 * ent w (fun ω => (A ω, B ω)) + ent w (fun ω => A ω + 3 • B ω) ≤
      14 * ent w A + 14 * ent w B + 13 * ent w (fun ω => A ω + B ω)) ∧
    (Function.Injective (fun g : G => (2 : ℕ) • g) →
      23 * ent w (fun ω => (A ω, B ω)) + ent w (fun ω => A ω + 4 • B ω) ≤
        16 * ent w A + 16 * ent w B + 15 * ent w (fun ω => A ω + B ω)) := by
  let a := ent w A
  let b := ent w B
  let h := ent w (fun ω => A ω + B ω)
  let j := ent w (fun ω => (A ω, B ω))
  let IA : Finset G := Finset.univ.image A
  let IB : Finset G := Finset.univ.image B
  let p₀ : Ω₀D IA IB → ℝ := fun q => massOf w (fun ω => (A ω, B ω)) (q.1.1, q.2.1)
  have hAB_sub : Finset.univ.image (fun ω => (A ω, B ω)) ⊆ IA ×ˢ IB := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ω, hω, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A hω, Finset.mem_image_of_mem B hω⟩
  have hp₀_prob : IsProb p₀ := by
    refine ⟨fun q => massOf_nonneg hw.nonneg _ _, ?_⟩
    change ∑ q : ↥IA × ↥IB, massOf w (fun ω => (A ω, B ω)) (q.1.1, q.2.1) = 1
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach, Finset.univ_eq_attach]
    rw [Finset.sum_attach IA (fun x => ∑ y ∈ IB.attach, massOf w (fun ω => (A ω, B ω)) (x, y.1))]
    have hinner : ∀ x ∈ IA,
        (∑ y ∈ IB.attach, massOf w (fun ω => (A ω, B ω)) (x, y.1)) =
          ∑ y ∈ IB, massOf w (fun ω => (A ω, B ω)) (x, y) :=
      fun x _ => Finset.sum_attach IB (fun y => massOf w (fun ω => (A ω, B ω)) (x, y))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product,
        sum_massOf_superset w (fun ω => (A ω, B ω)) hAB_sub, hw.sum_eq_one]
  let val₀ : Ω₀D IA IB → G × G := fun q => (q.1.1, q.2.1)
  have hmass₀ : ∀ g : G × G, massOf p₀ val₀ g = massOf w (fun ω => (A ω, B ω)) g := by
    intro ⟨u, v⟩
    by_cases huv : u ∈ IA ∧ v ∈ IB
    · rcases huv with ⟨hu, hv⟩
      let q₀ : Ω₀D IA IB := (⟨u, hu⟩, ⟨v, hv⟩)
      have hfilt : Finset.univ.filter (fun q : Ω₀D IA IB => val₀ q = (u, v)) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq
          rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
          exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · rintro rfl; rfl
      unfold massOf
      rw [hfilt, Finset.sum_singleton]
      rfl
    · have h0_lhs : massOf p₀ val₀ (u, v) = 0 := by
        unfold massOf
        refine Finset.sum_eq_zero (fun q hq => ?_)
        rw [Finset.mem_filter] at hq
        rcases Prod.ext_iff.mp hq.2 with ⟨rfl, rfl⟩
        exact (huv ⟨q.1.2, q.2.2⟩).elim
      have h0_rhs : massOf w (fun ω => (A ω, B ω)) (u, v) = 0 := by
        apply massOf_eq_zero_of_not_mem_image
        intro hmem
        exact huv (Finset.mem_product.mp (hAB_sub hmem))
      rw [h0_lhs, h0_rhs]
  have hent_p₀ : ent p₀ id = j := by
    have hinj : Function.Injective val₀ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← ent_comp_injective p₀ id hinj]
    exact ent_eq_of_massOf_eq hmass₀
  have hent_A₀ : ent p₀ (fun q => q.1.1) = a :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.fst)
  have hent_B₀ : ent p₀ (fun q => q.2.1) = b :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.snd)
  have hent_sum₀ : ent p₀ (fun q => q.1.1 + q.2.1) = h :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ (fun g => g.1 + g.2))
  have hent_fst₀ : ent p₀ Prod.fst = a := by
    rw [← hent_A₀, ← ent_comp_injective p₀ Prod.fst Subtype.val_injective]
  have hent_snd₀ : ent p₀ Prod.snd = b := by
    rw [← hent_B₀, ← ent_comp_injective p₀ Prod.snd Subtype.val_injective]

  -- Space `q₁ = (C, B, W₁)` (two i.i.d. draws of `B` given `C`) and `q₂ = (C, B, W₁, W₂)` (three draws)
  let ZA : Ω₀D IA IB → ↥IA := Prod.fst
  let q₁ : Ω₁D IA IB → ℝ := fiberProd p₀ ZA p₀ ZA
  have hq₁_prob : IsProb q₁ := fiberProd_isProb (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
  have hent_q₁ : ent q₁ id = 2 * j - a := by
    have hid := ent_id_fiberProd (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
    change ent q₁ id = ent p₀ id + ent p₀ id - ent p₀ ZA at hid
    linarith
  let ZA₁ : Ω₁D IA IB → ↥IA := fun x => x.1.1
  have hmarg_q₁_A : ∀ z : ↥IA, massOf q₁ ZA₁ z = massOf p₀ ZA z :=
    massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl) ZA
  let q₂ : Ω₂D IA IB → ℝ := fiberProd q₁ ZA₁ p₀ ZA
  have hq₂_prob : IsProb q₂ := fiberProd_isProb hq₁_prob hp₀_prob hmarg_q₁_A
  have hent_q₂ : ent q₂ id = 3 * j - 2 * a := by
    have hid := ent_id_fiberProd hq₁_prob hp₀_prob hmarg_q₁_A
    change ent q₂ id = ent q₁ id + ent p₀ id - ent q₁ ZA₁ at hid
    have heqZ : ent q₁ ZA₁ = ent p₀ ZA := ent_eq_of_massOf_eq hmarg_q₁_A
    linarith

  -- Random variables on `q₂`: `qC = C`, `qB = B`, `qW₁ = W₁`, `qW₂ = W₂`
  let qC : Ω₂D IA IB → G := fun z => z.1.1.1.1
  let qB : Ω₂D IA IB → G := fun z => z.1.1.2.1
  let qW₁ : Ω₂D IA IB → G := fun z => z.1.2.2.1
  let qW₂ : Ω₂D IA IB → G := fun z => z.2.2.1

  have hq₂_supp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
      z.1.1.1 = z.1.2.1 ∧ z.1.1.1 = z.2.1 := by
    intro z hz
    obtain ⟨hc2, hq1_ne, _⟩ := fiberProd_eq_of_ne_zero hz
    obtain ⟨hc1, _, _⟩ := fiberProd_eq_of_ne_zero hq1_ne
    exact ⟨hc1, hc2⟩

  have hent_qC : ent q₂ qC = a := by
    rw [← hent_A₀]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => x.1.1.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qCB : ent q₂ (fun z => (qB z, qC z)) = j := by
    have hinj : Function.Injective (fun q : Ω₀D IA IB => (q.2.1, q.1.1)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨hb, ha⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← hent_p₀, ← ent_comp_injective p₀ id hinj]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => (x.1.2.1, x.1.1.1))
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => (q.2.1, q.1.1))
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qCW₂ : ent q₂ (fun z => (qW₂ z, qC z)) = j := by
    have hinj : Function.Injective (fun q : Ω₀D IA IB => (q.2.1, q.1.1)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨hb, ha⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← hent_p₀, ← ent_comp_injective p₀ id hinj]
    have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 → (qW₂ z, qC z) = (z.2.2.1, z.2.1.1) := by
      intro z hz
      obtain ⟨_, hc2⟩ := hq₂_supp z hz
      exact Prod.ext rfl (congrArg Subtype.val hc2)
    rw [ent_eq_of_eq_on_support _ _ hsupp]
    exact ent_eq_of_massOf_eq
      (massOf_fiberProd_snd hq₁_prob hp₀_prob hmarg_q₁_A (fun q : Ω₀D IA IB => (q.2.1, q.1.1)))

  -- Symmetry helper: `(W₁, W₂, C)`, `(W₂, B, C)`, and `(W₁, B, C)` all have marginal `q₁`
  have hmarg_pair12 : ∀ u : Ω₁D IA IB,
      massOf q₂ (fun z => (z.1.2, z.2)) u = massOf q₁ id u := by
    intro ⟨u₁, u₂⟩
    rw [massOf_triple_12, massOf_id_eq]
    by_cases heq : u₁.1 = u₂.1
    · have hzero_off : ∀ x₁ : Ω₀D IA IB, x₁.1 ≠ u₁.1 → q₁ (x₁, u₁) = 0 := by
        intro x₁ hx
        change fiberProd p₀ ZA p₀ ZA (x₁, u₁) = 0
        unfold fiberProd; simp [ZA, hx]
      have hpoint : ∀ x₁ : Ω₀D IA IB,
          q₂ ((x₁, u₁), u₂) = q₁ (x₁, u₁) * (p₀ u₂ / massOf p₀ ZA u₁.1) := by
        intro x₁
        change fiberProd q₁ ZA₁ p₀ ZA ((x₁, u₁), u₂) = _
        unfold fiberProd
        by_cases hx : x₁.1 = u₁.1
        · have hx2 : ZA₁ (x₁, u₁) = ZA u₂ := hx.trans heq
          rw [ite_eq_left hx2, hmarg_q₁_A x₁.1]
          change q₁ (x₁, u₁) * p₀ u₂ / massOf p₀ ZA x₁.1 = _
          rw [hx]; ring
        · have hx2 : ZA₁ (x₁, u₁) ≠ ZA u₂ := fun h2 => hx (h2.trans heq.symm)
          rw [ite_eq_right hx2, hzero_off x₁ hx, zero_mul]
      simp_rw [hpoint, ← Finset.sum_mul]
      have hfst_sum := fiberProd_sum_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl) u₁
      change (∑ x₁ : Ω₀D IA IB, q₁ (x₁, u₁)) = p₀ u₁ at hfst_sum
      rw [hfst_sum]
      change p₀ u₁ * (p₀ u₂ / massOf p₀ ZA u₁.1) = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_left heq]; ring
    · have hall0 : ∀ x₁ : Ω₀D IA IB, q₂ ((x₁, u₁), u₂) = 0 := by
        intro x₁
        change fiberProd q₁ ZA₁ p₀ ZA ((x₁, u₁), u₂) = 0
        unfold fiberProd
        by_cases hx2 : ZA₁ (x₁, u₁) = ZA u₂
        · have hne1 : x₁.1 ≠ u₁.1 := fun h1 => heq (h1.symm.trans hx2)
          have hq1_0 : q₁ (x₁, u₁) = 0 := by
            change fiberProd p₀ ZA p₀ ZA (x₁, u₁) = 0
            unfold fiberProd; simp [ZA, hne1]
          rw [ite_eq_left hx2, hq1_0, zero_mul, zero_div]
        · rw [ite_eq_right hx2]
      rw [Finset.sum_eq_zero (fun x₁ _ => hall0 x₁)]
      change 0 = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_right heq]

  have hmarg_pair20 : ∀ u : Ω₁D IA IB,
      massOf q₂ (fun z => (z.2, z.1.1)) u = massOf q₁ id u := by
    intro ⟨u₁, u₂⟩
    rw [massOf_triple_20, massOf_id_eq]
    by_cases heq : u₁.1 = u₂.1
    · have hpoint : ∀ x₂ : Ω₀D IA IB,
          q₂ ((u₂, x₂), u₁) = q₁ (u₂, x₂) * (p₀ u₁ / massOf p₀ ZA u₁.1) := by
        intro x₂
        change fiberProd q₁ ZA₁ p₀ ZA ((u₂, x₂), u₁) = _
        unfold fiberProd
        have hx : ZA₁ (u₂, x₂) = ZA u₁ := heq.symm
        rw [ite_eq_left hx, hmarg_q₁_A u₂.1]
        change q₁ (u₂, x₂) * p₀ u₁ / massOf p₀ ZA u₂.1 = _
        rw [← heq]; ring
      simp_rw [hpoint, ← Finset.sum_mul]
      have hsnd_sum := fiberProd_sum_snd (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl) u₂
      change (∑ x₂ : Ω₀D IA IB, q₁ (u₂, x₂)) = p₀ u₂ at hsnd_sum
      rw [hsnd_sum]
      change p₀ u₂ * (p₀ u₁ / massOf p₀ ZA u₁.1) = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_left heq]; ring
    · have hall0 : ∀ x₂ : Ω₀D IA IB, q₂ ((u₂, x₂), u₁) = 0 := by
        intro x₂
        change fiberProd q₁ ZA₁ p₀ ZA ((u₂, x₂), u₁) = 0
        unfold fiberProd
        have hne : ZA₁ (u₂, x₂) ≠ ZA u₁ := fun h => heq h.symm
        rw [ite_eq_right hne]
      rw [Finset.sum_eq_zero (fun x₂ _ => hall0 x₂)]
      change 0 = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_right heq]

  have hmarg_pair10 : ∀ u : Ω₁D IA IB,
      massOf q₂ (fun z => (z.1.2, z.1.1)) u = massOf q₁ id u := by
    intro ⟨u₁, u₂⟩
    have h1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => (x.2, x.1)) (u₁, u₂)
    change massOf q₂ (fun z => (z.1.2, z.1.1)) (u₁, u₂) =
      massOf q₁ (fun x => (x.2, x.1)) (u₁, u₂) at h1
    rw [h1, massOf_id_eq]
    have hfilt : Finset.univ.filter (fun x : Ω₁D IA IB => (x.2, x.1) = (u₁, u₂)) = {(u₂, u₁)} := by
      ext ⟨x₁, x₂⟩
      simp [Prod.ext_iff, and_comm]
    unfold massOf
    rw [hfilt, Finset.sum_singleton]
    change fiberProd p₀ ZA p₀ ZA (u₂, u₁) = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
    unfold fiberProd
    by_cases h : ZA u₁ = ZA u₂
    · rw [ite_eq_left h.symm, ite_eq_left h]
      change p₀ u₂ * p₀ u₁ / massOf p₀ ZA (ZA u₂) = p₀ u₁ * p₀ u₂ / massOf p₀ ZA (ZA u₁)
      rw [h]; ring
    · have h' : ZA u₂ ≠ ZA u₁ := fun e => h e.symm
      rw [ite_eq_right h', ite_eq_right h]

  -- Entropy of `(qW₁ - r • qB, qC)` equals entropy of `(x.1.2.1 - r • x.2.2.1, x.1.1.1)` under `q₁`
  let Gfn : ℕ → ℝ := fun r => ent q₁ (fun x => (x.1.2.1 - r • x.2.2.1, x.1.1.1)) - j

  have hent_pair10_diff : ∀ r : ℕ,
      ent q₂ (fun z => (qW₁ z - r • qB z, qC z)) = j + Gfn r := by
    intro r
    have heq : ent q₂ (fun z => (qW₁ z - r • qB z, qC z)) =
        ent q₁ (fun x => (x.1.2.1 - r • x.2.2.1, x.1.1.1)) := by
      have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
          (qW₁ z - r • qB z, qC z) = (z.1.2.2.1 - r • z.1.1.2.1, z.1.2.1.1) := by
        intro z hz
        obtain ⟨hc1, _⟩ := hq₂_supp z hz
        exact Prod.ext rfl (congrArg Subtype.val hc1)
      rw [ent_eq_of_eq_on_support _ _ hsupp]
      exact ent_eq_of_massOf_eq
        (massOf_comp_eq_of_massOf_eq hmarg_pair10 (fun x : Ω₁D IA IB => (x.1.2.1 - r • x.2.2.1, x.1.1.1)))
    dsimp only [Gfn]
    linarith

  have hent_pair12_diff : ∀ r : ℕ,
      ent q₂ (fun z => (qW₁ z - r • qW₂ z, qC z)) = j + Gfn r := by
    intro r
    have heq : ent q₂ (fun z => (qW₁ z - r • qW₂ z, qC z)) =
        ent q₁ (fun x => (x.1.2.1 - r • x.2.2.1, x.1.1.1)) := by
      have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
          (qW₁ z - r • qW₂ z, qC z) = (z.1.2.2.1 - r • z.2.2.1, z.1.2.1.1) := by
        intro z hz
        obtain ⟨hc1, _⟩ := hq₂_supp z hz
        exact Prod.ext rfl (congrArg Subtype.val hc1)
      rw [ent_eq_of_eq_on_support _ _ hsupp]
      exact ent_eq_of_massOf_eq
        (massOf_comp_eq_of_massOf_eq hmarg_pair12 (fun x : Ω₁D IA IB => (x.1.2.1 - r • x.2.2.1, x.1.1.1)))
    dsimp only [Gfn]
    linarith

  have hent_pair20_diff : ∀ r : ℕ,
      ent q₂ (fun z => (qW₂ z - r • qB z, qC z)) = j + Gfn r := by
    intro r
    have heq : ent q₂ (fun z => (qW₂ z - r • qB z, qC z)) =
        ent q₁ (fun x => (x.1.2.1 - r • x.2.2.1, x.1.1.1)) := by
      have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
          (qW₂ z - r • qB z, qC z) = (z.2.2.1 - r • z.1.1.2.1, z.2.1.1) := by
        intro z hz
        obtain ⟨_, hc2⟩ := hq₂_supp z hz
        exact Prod.ext rfl (congrArg Subtype.val hc2)
      rw [ent_eq_of_eq_on_support _ _ hsupp]
      exact ent_eq_of_massOf_eq
        (massOf_comp_eq_of_massOf_eq hmarg_pair20 (fun x : Ω₁D IA IB => (x.1.2.1 - r • x.2.2.1, x.1.1.1)))
    dsimp only [Gfn]
    linarith

  -- Inequality 1: `Gfn 1 ≤ 2h + 2a + 2b - 3j`
  have hG1_le : Gfn 1 ≤ 2 * h + 2 * a + 2 * b - 3 * j := by
    let Uq : Ω₁D IA IB → G × G := fun x => (x.1.1.1 + x.1.2.1, x.1.1.1 + x.2.2.1)
    let Vq : Ω₁D IA IB → G × G := fun x => (x.1.2.1, x.2.2.1)
    have hcond := ent_cond_comp_le hq₁_prob Uq Vq (fun u : G × G => u.1 - u.2)
    have hUV : 2 * j - a ≤ ent q₁ (fun x => (Uq x, Vq x)) := by
      rw [← hent_q₁]
      refine ent_le_of_det_on_support hq₁_prob (fun x => (Uq x, Vq x)) id ?_
      intro x₁ x₂ hx₁ hx₂ heq
      obtain ⟨hc1, _, _⟩ := fiberProd_eq_of_ne_zero hx₁
      obtain ⟨hc2, _, _⟩ := fiberProd_eq_of_ne_zero hx₂
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hs1, _⟩
      rcases Prod.ext_iff.mp hv with ⟨hb1, hb2⟩
      dsimp only [Uq, Vq] at hs1 hb1 hb2
      rw [hb1] at hs1
      have ha_eq : x₁.1.1 = x₂.1.1 := Subtype.ext (add_right_cancel hs1)
      have ha2_eq : x₁.2.1 = x₂.2.1 := hc1.symm.trans (ha_eq.trans hc2)
      exact Prod.ext (Prod.ext ha_eq (Subtype.ext hb1)) (Prod.ext ha2_eq (Subtype.ext hb2))
    have hU_le : ent q₁ Uq ≤ 2 * h := by
      have hsub := ent_pair_le hq₁_prob
        (fun x : Ω₁D IA IB => x.1.1.1 + x.1.2.1) (fun x : Ω₁D IA IB => x.1.1.1 + x.2.2.1)
      have hs1 : ent q₁ (fun x : Ω₁D IA IB => x.1.1.1 + x.1.2.1) = h := by
        rw [← hent_sum₀]
        exact ent_eq_of_massOf_eq
          (massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
            (fun q : Ω₀D IA IB => q.1.1 + q.2.1))
      have hs2 : ent q₁ (fun x : Ω₁D IA IB => x.1.1.1 + x.2.2.1) = h := by
        have hsupp : ∀ x : Ω₁D IA IB, q₁ x ≠ 0 →
            x.1.1.1 + x.2.2.1 = x.2.1.1 + x.2.2.1 := by
          intro x hx
          obtain ⟨hc, _, _⟩ := fiberProd_eq_of_ne_zero hx
          rw [congrArg Subtype.val hc]
        rw [ent_eq_of_eq_on_support _ _ hsupp, ← hent_sum₀]
        exact ent_eq_of_massOf_eq
          (massOf_fiberProd_snd (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
            (fun q : Ω₀D IA IB => q.1.1 + q.2.1))
      linarith
    have hgV_le : ent q₁ (fun x => ((Uq x).1 - (Uq x).2, Vq x)) ≤ 2 * b := by
      have heq0 : (fun x : Ω₁D IA IB => ((Uq x).1 - (Uq x).2, Vq x)) =
          (fun x : Ω₁D IA IB => ((Vq x).1 - (Vq x).2, Vq x)) := by
        funext x
        exact Prod.ext (by change (x.1.1.1 + x.1.2.1) - (x.1.1.1 + x.2.2.1) = x.1.2.1 - x.2.2.1; abel) rfl
      have heq : ent q₁ (fun x => ((Uq x).1 - (Uq x).2, Vq x)) = ent q₁ Vq := by
        rw [heq0]
        refine ent_comp_injective q₁ Vq (f := fun v : G × G => (v.1 - v.2, v)) ?_
        intro _ _ he; exact (Prod.ext_iff.mp he).2
      have hsub := ent_pair_le hq₁_prob (fun x : Ω₁D IA IB => x.1.2.1) (fun x : Ω₁D IA IB => x.2.2.1)
      have hb1 : ent q₁ (fun x : Ω₁D IA IB => x.1.2.1) = b := by
        rw [← hent_B₀]
        exact ent_eq_of_massOf_eq
          (massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
            (fun q : Ω₀D IA IB => q.2.1))
      have hb2 : ent q₁ (fun x : Ω₁D IA IB => x.2.2.1) = b := by
        rw [← hent_B₀]
        exact ent_eq_of_massOf_eq
          (massOf_fiberProd_snd (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
            (fun q : Ω₀D IA IB => q.2.1))
      linarith
    have hg_eq : (fun x : Ω₁D IA IB => (Uq x).1 - (Uq x).2) =
        (fun x : Ω₁D IA IB => x.1.2.1 - (1 : ℕ) • x.2.2.1) := by
      funext x
      change (x.1.1.1 + x.1.2.1) - (x.1.1.1 + x.2.2.1) = x.1.2.1 - (1 : ℕ) • x.2.2.1
      abel
    have hpairC := ent_pair_le hq₁_prob
      (fun x : Ω₁D IA IB => x.1.2.1 - (1 : ℕ) • x.2.2.1) (fun x : Ω₁D IA IB => x.1.1.1)
    have hC1 : ent q₁ (fun x : Ω₁D IA IB => x.1.1.1) = a := by
      rw [← hent_A₀]
      exact ent_eq_of_massOf_eq
        (massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
          (fun q : Ω₀D IA IB => q.1.1))
    rw [hg_eq] at hcond
    dsimp only [Gfn]
    linarith

  -- Inequality 2 (step recurrence): `Gfn (r + 1) ≤ Gfn r + 2 * Gfn 1` for every `r : ℕ`
  have hG_step : ∀ r : ℕ, Gfn (r + 1) ≤ Gfn r + 2 * Gfn 1 := by
    intro r
    -- Part A: bound `H(qW₁ - qW₂ - r • qB, qC) ≤ j + Gfn r + Gfn 1`
    have hsubmod :
        ent q₂ (fun z => (qW₁ z - qW₂ z - r • qB z, qC z)) ≤ j + Gfn r + Gfn 1 := by
      let Ua : Ω₂D IA IB → (G × G) × G := fun z => ((qW₁ z - (1 : ℕ) • qW₂ z, qB z), qC z)
      let Va : Ω₂D IA IB → G := qW₂
      have hcond := ent_cond_comp_le hq₂_prob Ua Va (fun u => (u.1.1 - r • u.1.2, u.2))
      have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (Ua z, Va z)) := by
        rw [← hent_q₂]
        refine ent_le_of_det_on_support hq₂_prob (fun z => (Ua z, Va z)) id ?_
        intro z₁ z₂ hz₁ hz₂ heq
        obtain ⟨hc1₁, hc2₁⟩ := hq₂_supp z₁ hz₁
        obtain ⟨hc1₂, hc2₂⟩ := hq₂_supp z₂ hz₂
        rcases Prod.ext_iff.mp heq with ⟨hu, hw2⟩
        rcases Prod.ext_iff.mp hu with ⟨hpair, hc⟩
        rcases Prod.ext_iff.mp hpair with ⟨hw12, hb⟩
        dsimp only [Ua, Va, qW₁, qW₂, qB, qC] at hw12 hb hc hw2
        rw [one_nsmul, one_nsmul, hw2] at hw12
        have hw1 : z₁.1.2.2.1 = z₂.1.2.2.1 := sub_left_inj.mp hw12
        have hc_sub : z₁.1.1.1 = z₂.1.1.1 := Subtype.ext hc
        exact Prod.ext
          (Prod.ext (Prod.ext hc_sub (Subtype.ext hb))
            (Prod.ext (hc1₁.symm.trans (hc_sub.trans hc1₂)) (Subtype.ext hw1)))
          (Prod.ext (hc2₁.symm.trans (hc_sub.trans hc2₂)) (Subtype.ext hw2))
      have hU_le : ent q₂ Ua ≤ 2 * j - a + Gfn 1 := by
        have hcs := ent_cond_subadd hq₂_prob (fun z => qW₁ z - (1 : ℕ) • qW₂ z) qB qC
        have heqU : ent q₂ Ua =
            ent q₂ (fun z => (qW₁ z - (1 : ℕ) • qW₂ z, qB z, qC z)) := by
          refine ent_comp_injective q₂ (fun z => (qW₁ z - (1 : ℕ) • qW₂ z, qB z, qC z))
            (f := fun t : G × G × G => ((t.1, t.2.1), t.2.2)) ?_
          intro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩ he
          rcases Prod.ext_iff.mp he with ⟨hxy, hc⟩
          rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
          exact Prod.ext hx (Prod.ext hy hc)
        have h12 := hent_pair12_diff 1
        linarith
      have hgV_le :
          ent q₂ (fun z => ((qW₁ z - (1 : ℕ) • qW₂ z - r • qB z, qC z), qW₂ z)) ≤
            2 * j - a + Gfn r := by
        have hcongr :
            (fun z : Ω₂D IA IB => ((qW₁ z - (1 : ℕ) • qW₂ z - r • qB z, qC z), qW₂ z)) =
              (fun z : Ω₂D IA IB => (((qW₁ z - r • qB z) - qW₂ z, qC z), qW₂ z)) := by
          funext z
          refine Prod.ext (Prod.ext ?_ rfl) rfl
          rw [one_nsmul]; abel_nf
        rw [hcongr]
        have hbij' :
            ent q₂ (fun z => (((qW₁ z - r • qB z) - qW₂ z, qC z), qW₂ z)) =
              ent q₂ (fun z => (qW₁ z - r • qB z, qW₂ z, qC z)) := by
          refine ent_comp_injective q₂ (fun z => (qW₁ z - r • qB z, qW₂ z, qC z))
            (f := fun t : G × G × G => ((t.1 - t.2.1, t.2.2), t.2.1)) ?_
          intro ⟨u₁, w₁, c₁⟩ ⟨u₂, w₂, c₂⟩ he
          rcases Prod.ext_iff.mp he with ⟨huc, hw⟩
          rcases Prod.ext_iff.mp huc with ⟨hu, hc⟩
          dsimp only at hu hc hw
          rw [hw] at hu
          exact Prod.ext (sub_left_inj.mp hu) (Prod.ext hw hc)
        have hcs := ent_cond_subadd hq₂_prob (fun z => qW₁ z - r • qB z) qW₂ qC
        have h10 := hent_pair10_diff r
        linarith
      have hg_congr :
          (fun z : Ω₂D IA IB => (qW₁ z - (1 : ℕ) • qW₂ z - r • qB z, qC z)) =
            (fun z : Ω₂D IA IB => (qW₁ z - qW₂ z - r • qB z, qC z)) := by
        funext z; exact Prod.ext (by rw [one_nsmul]) rfl
      change ent q₂ (fun z => (Ua z, Va z)) - ent q₂ Ua ≤
        ent q₂ (fun z => ((qW₁ z - (1 : ℕ) • qW₂ z - r • qB z, qC z), qW₂ z)) -
          ent q₂ (fun z => (qW₁ z - (1 : ℕ) • qW₂ z - r • qB z, qC z)) at hcond
      rw [hg_congr] at hcond
      linarith
    -- Part B: sum `(qW₁ - qW₂ - r • qB)` and `(qW₂ - 1 • qB)` given `qC`
    let Ub : Ω₂D IA IB → (G × G) × G :=
      fun z => ((qW₁ z - qW₂ z - r • qB z, qW₂ z - (1 : ℕ) • qB z), qC z)
    let Vb : Ω₂D IA IB → G × G := fun z => (qW₁ z, qB z)
    have hcond := ent_cond_comp_le hq₂_prob Ub Vb (fun u => (u.1.1 + u.1.2, u.2))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (Ub z, Vb z)) := by
      rw [← hent_q₂]
      refine ent_le_of_det_on_support hq₂_prob (fun z => (Ub z, Vb z)) id ?_
      intro z₁ z₂ hz₁ hz₂ heq
      obtain ⟨hc1₁, hc2₁⟩ := hq₂_supp z₁ hz₁
      obtain ⟨hc1₂, hc2₂⟩ := hq₂_supp z₂ hz₂
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hpair, hc⟩
      rcases Prod.ext_iff.mp hpair with ⟨_, hw2b⟩
      rcases Prod.ext_iff.mp hv with ⟨hw1, hb⟩
      dsimp only [Ub, Vb, qW₁, qW₂, qB, qC] at hw2b hc hw1 hb
      rw [hb] at hw2b
      have hw2 : z₁.2.2.1 = z₂.2.2.1 := sub_left_inj.mp hw2b
      have hc_sub : z₁.1.1.1 = z₂.1.1.1 := Subtype.ext hc
      exact Prod.ext
        (Prod.ext (Prod.ext hc_sub (Subtype.ext hb))
          (Prod.ext (hc1₁.symm.trans (hc_sub.trans hc1₂)) (Subtype.ext hw1)))
        (Prod.ext (hc2₁.symm.trans (hc_sub.trans hc2₂)) (Subtype.ext hw2))
    have hU_le : ent q₂ Ub ≤ 2 * j - a + Gfn r + 2 * Gfn 1 := by
      have hcs := ent_cond_subadd hq₂_prob
        (fun z => qW₁ z - qW₂ z - r • qB z) (fun z => qW₂ z - (1 : ℕ) • qB z) qC
      have heqU : ent q₂ Ub =
          ent q₂ (fun z => (qW₁ z - qW₂ z - r • qB z, qW₂ z - (1 : ℕ) • qB z, qC z)) := by
        refine ent_comp_injective q₂
          (fun z => (qW₁ z - qW₂ z - r • qB z, qW₂ z - (1 : ℕ) • qB z, qC z))
          (f := fun t : G × G × G => ((t.1, t.2.1), t.2.2)) ?_
        intro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨hxy, hc⟩
        rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
        exact Prod.ext hx (Prod.ext hy hc)
      have h20 := hent_pair20_diff 1
      linarith
    have hg_id : ∀ z : Ω₂D IA IB,
        ((qW₁ z - qW₂ z - r • qB z) + (qW₂ z - (1 : ℕ) • qB z), qC z) =
        (qW₁ z - (r + 1) • qB z, qC z) := by
      intro z
      refine Prod.ext ?_ rfl
      rw [add_nsmul, one_nsmul]
      abel_nf
    have hgV_le :
        ent q₂ (fun z => ((qW₁ z - (r + 1) • qB z, qC z), Vb z)) ≤ 2 * j - a := by
      have hle1 : ent q₂ (fun z => ((qW₁ z - (r + 1) • qB z, qC z), Vb z)) ≤
          ent q₂ (fun z => (z.1.2, z.1.1)) := by
        refine ent_le_of_det_on_support hq₂_prob (fun z => (z.1.2, z.1.1))
          (fun z => ((qW₁ z - (r + 1) • qB z, qC z), Vb z)) ?_
        intro z₁ z₂ _ _ heq
        rcases Prod.ext_iff.mp heq with ⟨hw1, hcb⟩
        have hc : qC z₁ = qC z₂ := congrArg (fun q : Ω₀D IA IB => q.1.1) hcb
        have hb : qB z₁ = qB z₂ := congrArg (fun q : Ω₀D IA IB => q.2.1) hcb
        have hw : qW₁ z₁ = qW₁ z₂ := congrArg (fun q : Ω₀D IA IB => q.2.1) hw1
        exact Prod.ext (Prod.ext (by rw [hw, hb]) hc) (Prod.ext hw hb)
      have heq1 : ent q₂ (fun z => (z.1.2, z.1.1)) = ent q₁ id :=
        ent_eq_of_massOf_eq hmarg_pair10
      linarith
    change ent q₂ (fun z => (Ub z, Vb z)) - ent q₂ Ub ≤
      ent q₂ (fun z => (((qW₁ z - qW₂ z - r • qB z) + (qW₂ z - (1 : ℕ) • qB z), qC z), Vb z)) -
        ent q₂ (fun z => ((qW₁ z - qW₂ z - r • qB z) + (qW₂ z - (1 : ℕ) • qB z), qC z)) at hcond
    simp_rw [hg_id] at hcond
    have h10_succ := hent_pair10_diff (r + 1)
    linarith

  -- Inequality 3 (doubling): `h2 → Gfn 4 ≤ 2 * Gfn 2`
  have hG4_le : Function.Injective (fun g : G => (2 : ℕ) • g) → Gfn 4 ≤ 2 * Gfn 2 := by
    intro h2
    let Ud : Ω₂D IA IB → (G × G) × G :=
      fun z => ((qW₁ z - (2 : ℕ) • qW₂ z, (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z)), qC z)
    let Vd : Ω₂D IA IB → G × G := fun z => (qW₁ z, qB z)
    have hcond := ent_cond_comp_le hq₂_prob Ud Vd (fun u => (u.1.1 + u.1.2, u.2))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (Ud z, Vd z)) := by
      rw [← hent_q₂]
      refine ent_le_of_det_on_support hq₂_prob (fun z => (Ud z, Vd z)) id ?_
      intro z₁ z₂ hz₁ hz₂ heq
      obtain ⟨hc1₁, hc2₁⟩ := hq₂_supp z₁ hz₁
      obtain ⟨hc1₂, hc2₂⟩ := hq₂_supp z₂ hz₂
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hpair, hc⟩
      rcases Prod.ext_iff.mp hpair with ⟨hw12, _⟩
      rcases Prod.ext_iff.mp hv with ⟨hw1, hb⟩
      dsimp only [Ud, Vd, qW₁, qW₂, qB, qC] at hw12 hc hw1 hb
      rw [hw1] at hw12
      have h2w2 : (2 : ℕ) • z₁.2.2.1 = (2 : ℕ) • z₂.2.2.1 := sub_right_inj.mp hw12
      have hw2 : z₁.2.2.1 = z₂.2.2.1 := h2 h2w2
      have hc_sub : z₁.1.1.1 = z₂.1.1.1 := Subtype.ext hc
      exact Prod.ext
        (Prod.ext (Prod.ext hc_sub (Subtype.ext hb))
          (Prod.ext (hc1₁.symm.trans (hc_sub.trans hc1₂)) (Subtype.ext hw1)))
        (Prod.ext (hc2₁.symm.trans (hc_sub.trans hc2₂)) (Subtype.ext hw2))
    have hU_le : ent q₂ Ud ≤ 2 * j - a + 2 * Gfn 2 := by
      have hcs := ent_cond_subadd hq₂_prob
        (fun z => qW₁ z - (2 : ℕ) • qW₂ z)
        (fun z => (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z)) qC
      have heqU : ent q₂ Ud =
          ent q₂ (fun z => (qW₁ z - (2 : ℕ) • qW₂ z,
            (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z)) := by
        refine ent_comp_injective q₂
          (fun z => (qW₁ z - (2 : ℕ) • qW₂ z,
            (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z))
          (f := fun t : G × G × G => ((t.1, t.2.1), t.2.2)) ?_
        intro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨hxy, hc⟩
        rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
        exact Prod.ext hx (Prod.ext hy hc)
      have h2_inj_pair :
          ent q₂ (fun z => ((2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z)) =
            ent q₂ (fun z => (qW₂ z - (2 : ℕ) • qB z, qC z)) := by
        refine ent_comp_injective q₂ (fun z => (qW₂ z - (2 : ℕ) • qB z, qC z))
          (f := fun p : G × G => ((2 : ℕ) • p.1, p.2)) ?_
        intro ⟨g₁, c₁⟩ ⟨g₂, c₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨hg, hc⟩
        exact Prod.ext (h2 hg) hc
      have h12 := hent_pair12_diff 2
      have h20 := hent_pair20_diff 2
      linarith
    have hg_id : ∀ z : Ω₂D IA IB,
        ((qW₁ z - (2 : ℕ) • qW₂ z) + (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z) =
        (qW₁ z - (4 : ℕ) • qB z, qC z) := by
      intro z
      refine Prod.ext ?_ rfl
      rw [smul_sub, ← four_nsmul_eq_two_two]
      abel_nf
    have hgV_le :
        ent q₂ (fun z => ((qW₁ z - (4 : ℕ) • qB z, qC z), Vd z)) ≤ 2 * j - a := by
      have hle1 : ent q₂ (fun z => ((qW₁ z - (4 : ℕ) • qB z, qC z), Vd z)) ≤
          ent q₂ (fun z => (z.1.2, z.1.1)) := by
        refine ent_le_of_det_on_support hq₂_prob (fun z => (z.1.2, z.1.1))
          (fun z => ((qW₁ z - (4 : ℕ) • qB z, qC z), Vd z)) ?_
        intro z₁ z₂ _ _ heq
        rcases Prod.ext_iff.mp heq with ⟨hw1, hcb⟩
        have hc : qC z₁ = qC z₂ := congrArg (fun q : Ω₀D IA IB => q.1.1) hcb
        have hb : qB z₁ = qB z₂ := congrArg (fun q : Ω₀D IA IB => q.2.1) hcb
        have hw : qW₁ z₁ = qW₁ z₂ := congrArg (fun q : Ω₀D IA IB => q.2.1) hw1
        exact Prod.ext (Prod.ext (by rw [hw, hb]) hc) (Prod.ext hw hb)
      have heq1 : ent q₂ (fun z => (z.1.2, z.1.1)) = ent q₁ id :=
        ent_eq_of_massOf_eq hmarg_pair10
      linarith
    change ent q₂ (fun z => (Ud z, Vd z)) - ent q₂ Ud ≤
      ent q₂ (fun z =>
        (((qW₁ z - (2 : ℕ) • qW₂ z) + (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z), Vd z)) -
        ent q₂ (fun z =>
          ((qW₁ z - (2 : ℕ) • qW₂ z) + (2 : ℕ) • (qW₂ z - (2 : ℕ) • qB z), qC z)) at hcond
    simp_rw [hg_id] at hcond
    have h10_4 := hent_pair10_diff 4
    linarith

  -- Space `p₁ = (A, B, C)` (glued over `B`) and `p₂ = (A, B, C, W₁)` (glued over `C`)
  let ZB : Ω₀D IA IB → ↥IB := Prod.snd
  let p₁ : Ω₁D IA IB → ℝ := fiberProd p₀ ZB p₀ ZB
  have hp₁_prob : IsProb p₁ := fiberProd_isProb (Z₁ := ZB) (Z₂ := ZB) hp₀_prob hp₀_prob (fun _ => rfl)
  have hent_p₁ : ent p₁ id = 2 * j - b := by
    have hid := ent_id_fiberProd (Z₁ := ZB) (Z₂ := ZB) hp₀_prob hp₀_prob (fun _ => rfl)
    change ent p₁ id = ent p₀ id + ent p₀ id - ent p₀ ZB at hid
    linarith
  let ZC₁ : Ω₁D IA IB → ↥IA := fun x => x.2.1
  have hmarg_p₁_C : ∀ z : ↥IA, massOf p₁ ZC₁ z = massOf p₀ ZA z :=
    massOf_fiberProd_snd (Z₁ := ZB) (Z₂ := ZB) hp₀_prob hp₀_prob (fun _ => rfl) ZA
  let p₂ : Ω₂D IA IB → ℝ := fiberProd p₁ ZC₁ p₀ ZA
  have hp₂_prob : IsProb p₂ := fiberProd_isProb hp₁_prob hp₀_prob hmarg_p₁_C
  have hent_p₂ : ent p₂ id = 3 * j - a - b := by
    have hid := ent_id_fiberProd hp₁_prob hp₀_prob hmarg_p₁_C
    change ent p₂ id = ent p₁ id + ent p₀ id - ent p₁ ZC₁ at hid
    have heqZ : ent p₁ ZC₁ = ent p₀ ZA := ent_eq_of_massOf_eq hmarg_p₁_C
    linarith

  let vA : Ω₂D IA IB → G := fun y => y.1.1.1.1
  let vB : Ω₂D IA IB → G := fun y => y.1.1.2.1
  let vC : Ω₂D IA IB → G := fun y => y.1.2.1.1
  let vW : Ω₂D IA IB → G := fun y => y.2.2.1

  have hp₂_supp : ∀ y : Ω₂D IA IB, p₂ y ≠ 0 →
      y.1.1.2 = y.1.2.2 ∧ y.1.2.1 = y.2.1 := by
    intro y hy
    obtain ⟨hc, hp1_ne, _⟩ := fiberProd_eq_of_ne_zero hy
    obtain ⟨hb, _, _⟩ := fiberProd_eq_of_ne_zero hp1_ne
    exact ⟨hb, hc⟩

  -- Marginal of `(y.2, y.1.2)` under `p₂` equals `q₁`
  have hmarg_p₂_CW : ∀ u : Ω₁D IA IB,
      massOf p₂ (fun y => (y.2, y.1.2)) u = massOf q₁ id u := by
    intro ⟨u₁, u₂⟩
    rw [massOf_triple_21, massOf_id_eq]
    by_cases heq : u₁.1 = u₂.1
    · have hpoint : ∀ x₁ : Ω₀D IA IB,
          p₂ ((x₁, u₂), u₁) = p₁ (x₁, u₂) * (p₀ u₁ / massOf p₀ ZA u₁.1) := by
        intro x₁
        change fiberProd p₁ ZC₁ p₀ ZA ((x₁, u₂), u₁) = _
        unfold fiberProd
        have hx : ZC₁ (x₁, u₂) = ZA u₁ := heq.symm
        rw [ite_eq_left hx, hmarg_p₁_C u₂.1]
        change p₁ (x₁, u₂) * p₀ u₁ / massOf p₀ ZA u₂.1 = _
        rw [← heq]; ring
      simp_rw [hpoint, ← Finset.sum_mul]
      have hfst_sum := fiberProd_sum_fst (Z₁ := ZB) (Z₂ := ZB) hp₀_prob hp₀_prob (fun _ => rfl) u₂
      change (∑ x₁ : Ω₀D IA IB, p₁ (x₁, u₂)) = p₀ u₂ at hfst_sum
      rw [hfst_sum]
      change p₀ u₂ * (p₀ u₁ / massOf p₀ ZA u₁.1) = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_left heq]; ring
    · have hall0 : ∀ x₁ : Ω₀D IA IB, p₂ ((x₁, u₂), u₁) = 0 := by
        intro x₁
        change fiberProd p₁ ZC₁ p₀ ZA ((x₁, u₂), u₁) = 0
        unfold fiberProd
        have hne : ZC₁ (x₁, u₂) ≠ ZA u₁ := fun h => heq h.symm
        rw [ite_eq_right hne]
      rw [Finset.sum_eq_zero (fun x₁ _ => hall0 x₁)]
      change 0 = fiberProd p₀ ZA p₀ ZA (u₁, u₂)
      unfold fiberProd
      rw [ite_eq_right heq]

  have hent_p₂_WB : ∀ m : ℕ,
      ent p₂ (fun y => (vW y - m • vB y, vC y)) = j + Gfn m := by
    intro m
    have heq : ent p₂ (fun y => (vW y - m • vB y, vC y)) =
        ent q₁ (fun x => (x.1.2.1 - m • x.2.2.1, x.1.1.1)) := by
      have hsupp : ∀ y : Ω₂D IA IB, p₂ y ≠ 0 →
          (vW y - m • vB y, vC y) = (y.2.2.1 - m • y.1.2.2.1, y.2.1.1) := by
        intro y hy
        obtain ⟨hb, hc⟩ := hp₂_supp y hy
        dsimp only [vW, vB, vC]
        exact Prod.ext (by rw [congrArg Subtype.val hb]) (congrArg Subtype.val hc)
      rw [ent_eq_of_eq_on_support _ _ hsupp]
      exact ent_eq_of_massOf_eq
        (massOf_comp_eq_of_massOf_eq hmarg_p₂_CW
          (fun x : Ω₁D IA IB => (x.1.2.1 - m • x.2.2.1, x.1.1.1)))
    dsimp only [Gfn]
    linarith

  have hent_vC : ent p₂ vC = a := by
    rw [← hent_A₀]
    have hm1 := massOf_fiberProd_fst hp₁_prob hmarg_p₁_C (fun x : Ω₁D IA IB => x.2.1.1)
    have hm2 := massOf_fiberProd_snd (Z₁ := ZB) (Z₂ := ZB) hp₀_prob hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_vA : ent p₂ vA = a := by
    rw [← hent_A₀]
    have hm1 := massOf_fiberProd_fst hp₁_prob hmarg_p₁_C (fun x : Ω₁D IA IB => x.1.1.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZB) (Z₂ := ZB) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_vAB_sum : ent p₂ (fun y => vA y + vB y) = h := by
    rw [← hent_sum₀]
    have hm1 := massOf_fiberProd_fst hp₁_prob hmarg_p₁_C (fun x : Ω₁D IA IB => x.1.1.1 + x.1.2.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZB) (Z₂ := ZB) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1 + q.2.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_vAB_pair : ent p₂ (fun y => (vA y, vB y)) = j := by
    have hinj : Function.Injective val₀ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← hent_p₀, ← ent_comp_injective p₀ id hinj]
    have hm1 := massOf_fiberProd_fst hp₁_prob hmarg_p₁_C (fun x : Ω₁D IA IB => val₀ x.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZB) (Z₂ := ZB) hp₀_prob (fun _ => rfl) val₀
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_vCW_pair : ent p₂ (fun y => (vC y, vW y)) = j := by
    have hinj : Function.Injective val₀ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← hent_p₀, ← ent_comp_injective p₀ id hinj]
    have hsupp : ∀ y : Ω₂D IA IB, p₂ y ≠ 0 → (vC y, vW y) = val₀ y.2 := by
      intro y hy
      obtain ⟨_, hc⟩ := hp₂_supp y hy
      exact Prod.ext (congrArg Subtype.val hc) rfl
    rw [ent_eq_of_eq_on_support _ _ hsupp]
    exact ent_eq_of_massOf_eq (massOf_fiberProd_snd hp₁_prob hp₀_prob hmarg_p₁_C val₀)

  have hent_p₂_target : ∀ m : ℕ,
      ent p₂ (fun y => vA y + m • vB y) = ent w (fun ω => A ω + m • B ω) := by
    intro m
    have hm1 := massOf_fiberProd_fst hp₁_prob hmarg_p₁_C (fun x : Ω₁D IA IB => x.1.1.1 + m • x.1.2.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZB) (Z₂ := ZB) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1 + m • q.2.1)
    have hm0 := massOf_comp_eq_of_massOf_eq hmass₀ (fun g : G × G => g.1 + m • g.2)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans ((hm2 g).trans (hm0 g)))

  -- Inequality 4: `ent p₂ (vA + vW, vC) ≤ h + Gfn 1 + 2a + b - j`
  have hAW_le : ent p₂ (fun y => (vA y + vW y, vC y)) ≤ h + Gfn 1 + 2 * a + b - j := by
    let Ur : Ω₂D IA IB → (G × G) × G := fun y => ((vA y + vB y, vW y - (1 : ℕ) • vB y), vC y)
    let Vr : Ω₂D IA IB → G × G := fun y => (vA y, vW y)
    have hcond := ent_cond_comp_le hp₂_prob Ur Vr (fun u => (u.1.1 + u.1.2, u.2))
    have hUV : 3 * j - a - b ≤ ent p₂ (fun y => (Ur y, Vr y)) := by
      rw [← hent_p₂]
      refine ent_le_of_det_on_support hp₂_prob (fun y => (Ur y, Vr y)) id ?_
      intro y₁ y₂ hy₁ hy₂ heq
      obtain ⟨hb1, hc1⟩ := hp₂_supp y₁ hy₁
      obtain ⟨hb2, hc2⟩ := hp₂_supp y₂ hy₂
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hpair, hc⟩
      rcases Prod.ext_iff.mp hpair with ⟨hab, _⟩
      rcases Prod.ext_iff.mp hv with ⟨ha, hw⟩
      dsimp only [Ur, Vr, vA, vB, vC, vW] at hab hc ha hw
      rw [ha] at hab
      have hb : y₁.1.1.2 = y₂.1.1.2 := Subtype.ext (add_left_cancel hab)
      have hc_sub : y₁.1.2.1 = y₂.1.2.1 := Subtype.ext hc
      exact Prod.ext
        (Prod.ext (Prod.ext (Subtype.ext ha) hb)
          (Prod.ext hc_sub (hb1.symm.trans (hb.trans hb2))))
        (Prod.ext (hc1.symm.trans (hc_sub.trans hc2)) (Subtype.ext hw))
    have hU_le : ent p₂ Ur ≤ h + j + Gfn 1 := by
      have hcs := ent_cond_subadd hp₂_prob (fun y => vA y + vB y) (fun y => vW y - (1 : ℕ) • vB y) vC
      have heqU : ent p₂ Ur =
          ent p₂ (fun y => (vA y + vB y, vW y - (1 : ℕ) • vB y, vC y)) := by
        refine ent_comp_injective p₂
          (fun y => (vA y + vB y, vW y - (1 : ℕ) • vB y, vC y))
          (f := fun t : G × G × G => ((t.1, t.2.1), t.2.2)) ?_
        intro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨hxy, hc⟩
        rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
        exact Prod.ext hx (Prod.ext hy hc)
      have hsumC := ent_pair_le hp₂_prob (fun y => vA y + vB y) vC
      have hwb1 := hent_p₂_WB 1
      linarith
    have hg_id : ∀ y : Ω₂D IA IB,
        ((vA y + vB y) + (vW y - (1 : ℕ) • vB y), vC y) =
        (vA y + vW y, vC y) := by
      intro y
      refine Prod.ext ?_ rfl
      rw [one_nsmul]; abel_nf
    have hgV_le : ent p₂ (fun y => ((vA y + vW y, vC y), Vr y)) ≤ a + j := by
      have hbij : ent p₂ (fun y => ((vA y + vW y, vC y), Vr y)) =
          ent p₂ (fun y => (vA y, (vC y, vW y))) := by
        refine ent_comp_injective p₂ (fun y => (vA y, (vC y, vW y)))
          (f := fun t : G × (G × G) => ((t.1 + t.2.2, t.2.1), (t.1, t.2.2))) ?_
        intro ⟨a₁, c₁, w₁⟩ ⟨a₂, c₂, w₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨h1, h2⟩
        rcases Prod.ext_iff.mp h1 with ⟨_, hc⟩
        rcases Prod.ext_iff.mp h2 with ⟨ha, hw⟩
        exact Prod.ext ha (Prod.ext hc hw)
      have hsub := ent_pair_le hp₂_prob vA (fun y => (vC y, vW y))
      linarith
    change ent p₂ (fun y => (Ur y, Vr y)) - ent p₂ Ur ≤
      ent p₂ (fun y => (((vA y + vB y) + (vW y - (1 : ℕ) • vB y), vC y), Vr y)) -
        ent p₂ (fun y => ((vA y + vB y) + (vW y - (1 : ℕ) • vB y), vC y)) at hcond
    simp_rw [hg_id] at hcond
    linarith

  -- Inequality 5 (restoration for arbitrary `m : ℕ`):
  -- `ent w (A + m • B) ≤ h + 2a + 2b - 2j + Gfn 1 + Gfn m`
  have hrestore : ∀ m : ℕ,
      ent w (fun ω => A ω + m • B ω) ≤ h + 2 * a + 2 * b - 2 * j + Gfn 1 + Gfn m := by
    intro m
    let Um : Ω₂D IA IB → (G × G) × G := fun y => ((vA y + vW y, vW y - m • vB y), vC y)
    let Vm : Ω₂D IA IB → G × G := fun y => (vA y, vB y)
    have hcond := ent_cond_comp_le hp₂_prob Um Vm (fun u => u.1.1 - u.1.2)
    have hUV : 3 * j - a - b ≤ ent p₂ (fun y => (Um y, Vm y)) := by
      rw [← hent_p₂]
      refine ent_le_of_det_on_support hp₂_prob (fun y => (Um y, Vm y)) id ?_
      intro y₁ y₂ hy₁ hy₂ heq
      obtain ⟨hb1, hc1⟩ := hp₂_supp y₁ hy₁
      obtain ⟨hb2, hc2⟩ := hp₂_supp y₂ hy₂
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hpair, hc⟩
      rcases Prod.ext_iff.mp hpair with ⟨haw, _⟩
      rcases Prod.ext_iff.mp hv with ⟨ha, hb⟩
      dsimp only [Um, Vm, vA, vB, vC, vW] at haw hc ha hb
      rw [ha] at haw
      have hw : y₁.2.2 = y₂.2.2 := Subtype.ext (add_left_cancel haw)
      have hb_sub : y₁.1.1.2 = y₂.1.1.2 := Subtype.ext hb
      have hc_sub : y₁.1.2.1 = y₂.1.2.1 := Subtype.ext hc
      exact Prod.ext
        (Prod.ext (Prod.ext (Subtype.ext ha) hb_sub)
          (Prod.ext hc_sub (hb1.symm.trans (hb_sub.trans hb2))))
        (Prod.ext (hc1.symm.trans (hc_sub.trans hc2)) hw)
    have hU_le : ent p₂ Um ≤ h + a + b + Gfn 1 + Gfn m := by
      have hcs := ent_cond_subadd hp₂_prob (fun y => vA y + vW y) (fun y => vW y - m • vB y) vC
      have heqU : ent p₂ Um =
          ent p₂ (fun y => (vA y + vW y, vW y - m • vB y, vC y)) := by
        refine ent_comp_injective p₂
          (fun y => (vA y + vW y, vW y - m • vB y, vC y))
          (f := fun t : G × G × G => ((t.1, t.2.1), t.2.2)) ?_
        intro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩ he
        rcases Prod.ext_iff.mp he with ⟨hxy, hc⟩
        rcases Prod.ext_iff.mp hxy with ⟨hx, hy⟩
        exact Prod.ext hx (Prod.ext hy hc)
      have hwbm := hent_p₂_WB m
      linarith
    have hg_id : ∀ y : Ω₂D IA IB,
        (vA y + vW y) - (vW y - m • vB y) = vA y + m • vB y := by
      intro y; abel
    have hgV_eq : ent p₂ (fun y => (vA y + m • vB y, Vm y)) = j := by
      rw [← hent_vAB_pair]
      refine ent_comp_injective p₂ Vm (f := fun p : G × G => (p.1 + m • p.2, p)) ?_
      intro _ _ he; exact (Prod.ext_iff.mp he).2
    change ent p₂ (fun y => (Um y, Vm y)) - ent p₂ Um ≤
      ent p₂ (fun y => ((vA y + vW y) - (vW y - m • vB y), Vm y)) -
        ent p₂ (fun y => (vA y + vW y) - (vW y - m • vB y)) at hcond
    simp_rw [hg_id] at hcond
    rw [hent_p₂_target m] at hcond
    linarith

  have hG2 := hG_step 1
  have hG3 := hG_step 2
  refine ⟨?_, ?_⟩
  · have hr3 := hrestore 3
    linarith
  · intro h2
    have h4 := hG4_le h2
    have hr4 := hrestore 4
    linarith

/-- **Group-level weighted `41/21` inequality (`C04b` §1)** on **every** abelian group `G`:
`20 * H(A, B) + H(A + 3 • B) ≤ 14 * H(A) + 14 * H(B) + 13 * H(A + B)`. -/
theorem add_three_nsmul_weighted_ent_le {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    20 * ent w (fun ω => (A ω, B ω)) + ent w (fun ω => A ω + 3 • B ω) ≤
      14 * ent w A + 14 * ent w B + 13 * ent w (fun ω => A ω + B ω) :=
  (dilate_three_and_four_core hw A B).1

/-- **Group-level `41/21` inequality (`C04b` §1)** on **every** abelian group `G`:
`21 * H(A + 3 • B) ≤ 14 * H(A) + 14 * H(B) + 13 * H(A + B)`. -/
theorem add_three_nsmul_ent_le {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    21 * ent w (fun ω => A ω + 3 • B ω) ≤
      14 * ent w A + 14 * ent w B + 13 * ent w (fun ω => A ω + B ω) := by
  have hw_ineq := add_three_nsmul_weighted_ent_le hw A B
  have hle : ent w (fun ω => A ω + 3 • B ω) ≤ ent w (fun ω => (A ω, B ω)) :=
    ent_comp_le hw (fun ω => (A ω, B ω)) (fun q => q.1 + 3 • q.2)
  linarith

/-- **Weighted `47/24` slope `-3` inequality** in any abelian group `G` without `2`-torsion:
`23 * H(X, Y) + H(X - 3 • Y) ≤ 15 * H(X) + 16 * H(Y) + 16 * H(X + Y)`. -/
theorem slope_minus_three_weighted_forty_seven_of_two_nsmul_inj {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → G) :
    23 * ent w (fun ω => (X ω, Y ω)) + ent w (fun ω => X ω - 3 • Y ω) ≤
      15 * ent w X + 16 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) := by
  let A : Ω → G := fun ω => X ω + Y ω
  let B : Ω → G := fun ω => -(Y ω)
  have hcore := (dilate_three_and_four_core hw A B).2 h2
  have hinj_pair : Function.Injective (fun q : G × G => (q.1 + q.2, -q.2)) := by
    intro q₁ q₂ hq
    rcases Prod.ext_iff.mp hq with ⟨hadd, hneg⟩
    dsimp only at hadd hneg
    have hy : q₁.2 = q₂.2 := neg_injective hneg
    rw [hy] at hadd
    exact Prod.ext (add_right_cancel hadd) hy
  have hpair : ent w (fun ω => (A ω, B ω)) = ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_injective w (fun ω => (X ω, Y ω)) hinj_pair
  have hB : ent w B = ent w Y := ent_comp_injective w Y neg_injective
  have hsum : (fun ω => A ω + B ω) = X := by
    funext ω; change (X ω + Y ω) + -(Y ω) = X ω; abel
  have htarget : (fun ω => A ω + 4 • B ω) = (fun ω => X ω - 3 • Y ω) := by
    funext ω
    change (X ω + Y ω) + (4 : ℕ) • (-(Y ω)) = X ω - (3 : ℕ) • Y ω
    have h4 : (4 : ℕ) = 3 + 1 := rfl
    rw [h4, add_nsmul, one_nsmul]
    abel
  rw [hpair, hB, hsum, htarget] at hcore
  linarith

/-- **`47/24` slope `-3` inequality** in any abelian group `G` without `2`-torsion:
`24 * H(X - 3 • Y) ≤ 15 * H(X) + 16 * H(Y) + 16 * H(X + Y)`. -/
theorem slope_minus_three_forty_seven_of_two_nsmul_inj {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → G) :
    24 * ent w (fun ω => X ω - 3 • Y ω) ≤
      15 * ent w X + 16 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) := by
  have hw_ineq := slope_minus_three_weighted_forty_seven_of_two_nsmul_inj h2 hw X Y
  have hle : ent w (fun ω => X ω - 3 • Y ω) ≤ ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_le hw (fun ω => (X ω, Y ω)) (fun q => q.1 - 3 • q.2)
  linarith

/-- **`47/24` slope `-3` inequality on `𝔽_p^n = (Fin n → ZMod p)` for every prime `p ≥ 5`**. -/
theorem slope_minus_three_forty_seven_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → (Fin n → ZMod p)) :
    24 * ent w (fun ω => X ω - 3 • Y ω) ≤
      15 * ent w X + 16 * ent w Y + 16 * ent w (fun ω => X ω + Y ω) :=
  slope_minus_three_forty_seven_of_two_nsmul_inj
    (two_nsmul_injective_of_prime_ge_three hp_prime (by omega : 3 ≤ p)) hw X Y

/-- **Weighted `47/24` 4-AP upper bound on `𝔽_p^n = (Fin n → ZMod p)` for every prime `p ≥ 5`**:
`24 * H(X + 3 • D) ≤ 15 * H(X) + 16 * H(X + D) + 16 * H(X + 2 • D)`. -/
theorem four_ap_upper_forty_seven_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    24 * ent w (fun ω => X ω + 3 • D ω) ≤
      15 * ent w X + 16 * ent w (fun ω => X ω + D ω) +
        16 * ent w (fun ω => X ω + 2 • D ω) := by
  have h2 : Function.Injective (fun v : Fin n → ZMod p => (2 : ℕ) • v) :=
    two_nsmul_injective_of_prime_ge_three hp_prime (by omega : 3 ≤ p)
  let Y : Ω → (Fin n → ZMod p) := fun ω => X ω + 2 • D ω
  have hmain := slope_minus_three_forty_seven_of_two_nsmul_inj h2 hw X Y
  have hsum_id : (fun ω => X ω + Y ω) = (fun ω => (2 : ℕ) • (X ω + D ω)) := by
    funext ω; change X ω + (X ω + 2 • D ω) = (2 : ℕ) • (X ω + D ω); abel
  have hdiff_id : (fun ω => X ω - 3 • Y ω) = (fun ω => -((2 : ℕ) • (X ω + 3 • D ω))) := by
    funext ω; change X ω - 3 • (X ω + 2 • D ω) = -((2 : ℕ) • (X ω + 3 • D ω)); abel
  have hsum_ent : ent w (fun ω => X ω + Y ω) = ent w (fun ω => X ω + D ω) := by
    rw [hsum_id]
    exact ent_comp_injective w (fun ω => X ω + D ω) h2
  have hdiff_ent : ent w (fun ω => X ω - 3 • Y ω) = ent w (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective w (fun ω => X ω + 3 • D ω) (neg_injective.comp h2)
  rw [hsum_ent, hdiff_ent] at hmain
  linarith

/-- **Uniform `47/24` `max`-form 4-AP upper bound on `𝔽_p^n` for every prime `p ≥ 5` and all `n`**:
`24 * H(X + 3 • D) ≤ 47 * max(H(X), H(X + D), H(X + 2 • D))`. -/
theorem four_ap_max_upper_forty_seven_prime_ge_five {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    24 * ent w (fun ω => X ω + 3 • D ω) ≤
      47 * max (ent w X) (max (ent w (fun ω => X ω + D ω))
        (ent w (fun ω => X ω + 2 • D ω))) := by
  have hmain := four_ap_upper_forty_seven_prime_ge_five hp_prime hp5 n hw X D
  let Mmax := max (ent w X) (max (ent w (fun ω => X ω + D ω)) (ent w (fun ω => X ω + 2 • D ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => X ω + 2 • D ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end ConditionalCopyDilate

/-! ## Section 4: Unconditional Selector-Free `25/13` Bound on `A + 3 • B` (All Abelian Groups & `𝔽_11^n`) -/

section TwentyFiveThirteen

set_option synthInstance.maxSize 512 in
/-- **Unconditional selector-free weighted `25/13` inequality** on **every** abelian group `G`:
`12 * H(A, B) + H(A + 3 • B) ≤ 9 * H(A) + 7 * H(B) + 9 * H(A + B)`.

Proved purely by 15 integer-weight Shannon submodularity/subadditivity inequalities and `S₃`
symmetry on the 4-variable conditional-copy space `q₂ = (C, B, W₁, W₂)` where `(B, W₁, W₂)` are
three i.i.d. draws of `B` given `C` (with `(C, B)` distributed as `(A, B)`). -/
theorem add_three_nsmul_weighted_twenty_five_ent_le.{u, v} {Ω : Type u} {G : Type v} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    12 * ent w (fun ω => (A ω, B ω)) + ent w (fun ω => A ω + 3 • B ω) ≤
      9 * ent w A + 7 * ent w B + 9 * ent w (fun ω => A ω + B ω) := by
  let a := ent w A
  let b := ent w B
  let h := ent w (fun ω => A ω + B ω)
  let j := ent w (fun ω => (A ω, B ω))
  let t := ent w (fun ω => A ω + 3 • B ω)
  let IA : Finset G := Finset.univ.image A
  let IB : Finset G := Finset.univ.image B
  let p₀ : Ω₀D IA IB → ℝ := fun q => massOf w (fun ω => (A ω, B ω)) (q.1.1, q.2.1)
  have hAB_sub : Finset.univ.image (fun ω => (A ω, B ω)) ⊆ IA ×ˢ IB := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ω, hω, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A hω, Finset.mem_image_of_mem B hω⟩
  have hp₀_prob : IsProb p₀ := by
    refine ⟨fun q => massOf_nonneg hw.nonneg _ _, ?_⟩
    change ∑ q : ↥IA × ↥IB, massOf w (fun ω => (A ω, B ω)) (q.1.1, q.2.1) = 1
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach, Finset.univ_eq_attach]
    rw [Finset.sum_attach IA (fun x => ∑ y ∈ IB.attach, massOf w (fun ω => (A ω, B ω)) (x, y.1))]
    have hinner : ∀ x ∈ IA,
        (∑ y ∈ IB.attach, massOf w (fun ω => (A ω, B ω)) (x, y.1)) =
          ∑ y ∈ IB, massOf w (fun ω => (A ω, B ω)) (x, y) :=
      fun x _ => Finset.sum_attach IB (fun y => massOf w (fun ω => (A ω, B ω)) (x, y))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product,
        sum_massOf_superset w (fun ω => (A ω, B ω)) hAB_sub, hw.sum_eq_one]
  let val₀ : Ω₀D IA IB → G × G := fun q => (q.1.1, q.2.1)
  have hmass₀ : ∀ g : G × G, massOf p₀ val₀ g = massOf w (fun ω => (A ω, B ω)) g := by
    intro ⟨u, v⟩
    by_cases huv : u ∈ IA ∧ v ∈ IB
    · rcases huv with ⟨hu, hv⟩
      let q₀ : Ω₀D IA IB := (⟨u, hu⟩, ⟨v, hv⟩)
      have hfilt : Finset.univ.filter (fun q : Ω₀D IA IB => val₀ q = (u, v)) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro heq
          rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
          exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · rintro rfl; rfl
      unfold massOf
      rw [hfilt, Finset.sum_singleton]
      rfl
    · have h0_lhs : massOf p₀ val₀ (u, v) = 0 := by
        unfold massOf
        refine Finset.sum_eq_zero (fun q hq => ?_)
        rw [Finset.mem_filter] at hq
        rcases Prod.ext_iff.mp hq.2 with ⟨rfl, rfl⟩
        exact (huv ⟨q.1.2, q.2.2⟩).elim
      have h0_rhs : massOf w (fun ω => (A ω, B ω)) (u, v) = 0 := by
        apply massOf_eq_zero_of_not_mem_image
        intro hmem
        exact huv (Finset.mem_product.mp (hAB_sub hmem))
      rw [h0_lhs, h0_rhs]
  have hent_p₀ : ent p₀ id = j := by
    have hinj : Function.Injective val₀ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← ent_comp_injective p₀ id hinj]
    exact ent_eq_of_massOf_eq hmass₀
  have hent_A₀ : ent p₀ (fun q => q.1.1) = a :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.fst)
  have hent_B₀ : ent p₀ (fun q => q.2.1) = b :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.snd)
  have hent_sum₀ : ent p₀ (fun q => q.1.1 + q.2.1) = h :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ (fun g => g.1 + g.2))
  have hent_target₀ : ent p₀ (fun q => q.1.1 + 3 • q.2.1) = t :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ (fun g => g.1 + 3 • g.2))
  have hent_fst₀ : ent p₀ Prod.fst = a := by
    rw [← hent_A₀, ← ent_comp_injective p₀ Prod.fst Subtype.val_injective]

  -- Space `q₁ = (C, B, W₁)` and `q₂ = (C, B, W₁, W₂)` (three i.i.d. copies of `B` given `C`)
  let ZA : Ω₀D IA IB → ↥IA := Prod.fst
  let q₁ : Ω₁D IA IB → ℝ := fiberProd p₀ ZA p₀ ZA
  have hq₁_prob : IsProb q₁ := fiberProd_isProb (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
  have hent_q₁ : ent q₁ id = 2 * j - a := by
    have hid := ent_id_fiberProd (Z₁ := ZA) (Z₂ := ZA) hp₀_prob hp₀_prob (fun _ => rfl)
    change ent q₁ id = ent p₀ id + ent p₀ id - ent p₀ ZA at hid
    linarith
  let ZA₁ : Ω₁D IA IB → ↥IA := fun x => x.1.1
  have hmarg_q₁_A : ∀ z : ↥IA, massOf q₁ ZA₁ z = massOf p₀ ZA z :=
    massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl) ZA
  let q₂ : Ω₂D IA IB → ℝ := fiberProd q₁ ZA₁ p₀ ZA
  have hq₂_prob : IsProb q₂ := fiberProd_isProb hq₁_prob hp₀_prob hmarg_q₁_A
  have hent_q₂ : ent q₂ id = 3 * j - 2 * a := by
    have hid := ent_id_fiberProd hq₁_prob hp₀_prob hmarg_q₁_A
    change ent q₂ id = ent q₁ id + ent p₀ id - ent q₁ ZA₁ at hid
    have heqZ : ent q₁ ZA₁ = ent p₀ ZA := ent_eq_of_massOf_eq hmarg_q₁_A
    linarith

  -- Random variables on `q₂`: `qC = C`, `qB = B`, `qW₁ = W₁`, `qW₂ = W₂`
  let qC : Ω₂D IA IB → G := fun z => z.1.1.1.1
  let qB : Ω₂D IA IB → G := fun z => z.1.1.2.1
  let qW₁ : Ω₂D IA IB → G := fun z => z.1.2.2.1
  let qW₂ : Ω₂D IA IB → G := fun z => z.2.2.1

  have hq₂_supp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
      z.1.1.1 = z.1.2.1 ∧ z.1.1.1 = z.2.1 := by
    intro z hz
    obtain ⟨hc2, hq1_ne, _⟩ := fiberProd_eq_of_ne_zero hz
    obtain ⟨hc1, _, _⟩ := fiberProd_eq_of_ne_zero hq1_ne
    exact ⟨hc1, hc2⟩

  -- Explicit symmetric formula for `q₂`, yielding `S₃` invariance on `(B, W₁, W₂)` given `C`
  have hq₂_formula : ∀ x₀ x₁ x₂ : Ω₀D IA IB,
      q₂ ((x₀, x₁), x₂) =
        if x₀.1 = x₁.1 ∧ x₀.1 = x₂.1 then
          p₀ x₀ * p₀ x₁ * p₀ x₂ / (massOf p₀ ZA x₀.1) ^ 2
        else 0 := by
    intro x₀ x₁ x₂
    change fiberProd q₁ ZA₁ p₀ ZA ((x₀, x₁), x₂) = _
    unfold fiberProd
    by_cases h02 : x₀.1 = x₂.1
    · rw [ite_eq_left (h02 : ZA₁ (x₀, x₁) = ZA x₂), hmarg_q₁_A x₀.1]
      change fiberProd p₀ ZA p₀ ZA (x₀, x₁) * p₀ x₂ / massOf p₀ ZA x₀.1 = _
      unfold fiberProd
      by_cases h01 : x₀.1 = x₁.1
      · rw [ite_eq_left (h01 : ZA x₀ = ZA x₁), ite_eq_left ⟨h01, h02⟩]
        change p₀ x₀ * p₀ x₁ / massOf p₀ ZA x₀.1 * p₀ x₂ / massOf p₀ ZA x₀.1 =
          p₀ x₀ * p₀ x₁ * p₀ x₂ / (massOf p₀ ZA x₀.1) ^ 2
        ring
      · have hne : ¬ (x₀.1 = x₁.1 ∧ x₀.1 = x₂.1) := fun h => h01 h.1
        rw [ite_eq_right (h01 : ZA x₀ ≠ ZA x₁), ite_eq_right hne]
        ring
    · have hne : ¬ (x₀.1 = x₁.1 ∧ x₀.1 = x₂.1) := fun h => h02 h.2
      rw [ite_eq_right (h02 : ZA₁ (x₀, x₁) ≠ ZA x₂), ite_eq_right hne]

  let swap01 : Ω₂D IA IB → Ω₂D IA IB := fun z => ((z.1.2, z.1.1), z.2)
  let swap12 : Ω₂D IA IB → Ω₂D IA IB := fun z => ((z.1.1, z.2), z.1.2)
  let swap02 : Ω₂D IA IB → Ω₂D IA IB := fun z => ((z.2, z.1.2), z.1.1)

  have hq₂_swap01 : ∀ z : Ω₂D IA IB, q₂ (swap01 z) = q₂ z := by
    rintro ⟨⟨x₀, x₁⟩, x₂⟩
    dsimp only [swap01]
    rw [hq₂_formula, hq₂_formula]
    by_cases h : x₀.1 = x₁.1 ∧ x₀.1 = x₂.1
    · have h' : x₁.1 = x₀.1 ∧ x₁.1 = x₂.1 := ⟨h.1.symm, h.1.symm.trans h.2⟩
      rw [ite_eq_left h', ite_eq_left h, h.1]; ring
    · have h' : ¬ (x₁.1 = x₀.1 ∧ x₁.1 = x₂.1) :=
        fun ⟨h1, h2⟩ => h ⟨h1.symm, h1.symm.trans h2⟩
      rw [ite_eq_right h', ite_eq_right h]

  have hq₂_swap12 : ∀ z : Ω₂D IA IB, q₂ (swap12 z) = q₂ z := by
    rintro ⟨⟨x₀, x₁⟩, x₂⟩
    dsimp only [swap12]
    rw [hq₂_formula, hq₂_formula]
    by_cases h : x₀.1 = x₁.1 ∧ x₀.1 = x₂.1
    · have h' : x₀.1 = x₂.1 ∧ x₀.1 = x₁.1 := ⟨h.2, h.1⟩
      rw [ite_eq_left h', ite_eq_left h]; ring
    · have h' : ¬ (x₀.1 = x₂.1 ∧ x₀.1 = x₁.1) := fun ⟨h2, h1⟩ => h ⟨h1, h2⟩
      rw [ite_eq_right h', ite_eq_right h]

  have hq₂_swap02 : ∀ z : Ω₂D IA IB, q₂ (swap02 z) = q₂ z := by
    rintro ⟨⟨x₀, x₁⟩, x₂⟩
    dsimp only [swap02]
    rw [hq₂_formula, hq₂_formula]
    by_cases h : x₀.1 = x₁.1 ∧ x₀.1 = x₂.1
    · have h' : x₂.1 = x₁.1 ∧ x₂.1 = x₀.1 := ⟨h.2.symm.trans h.1, h.2.symm⟩
      rw [ite_eq_left h', ite_eq_left h, h.2]; ring
    · have h' : ¬ (x₂.1 = x₁.1 ∧ x₂.1 = x₀.1) :=
        fun ⟨h1, h2⟩ => h ⟨h2.symm.trans h1, h2.symm⟩
      rw [ite_eq_right h', ite_eq_right h]

  have hent_swap01 : ∀ {α : Type v} [DecidableEq α] (f : G → G → G → G → α),
      ent q₂ (fun z => f (qC z) (qW₁ z) (qB z) (qW₂ z)) =
        ent q₂ (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z)) := by
    intro α _ f
    have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
        f (qC z) (qW₁ z) (qB z) (qW₂ z) =
          f (qC (swap01 z)) (qB (swap01 z)) (qW₁ (swap01 z)) (qW₂ (swap01 z)) := by
      intro z hz
      obtain ⟨hc1, _⟩ := hq₂_supp z hz
      dsimp only [swap01, qC, qB, qW₁, qW₂]
      rw [congrArg Subtype.val hc1]
    rw [ent_eq_of_eq_on_support _ _ hsupp]
    exact ent_comp_invol swap01 (fun ⟨⟨_, _⟩, _⟩ => rfl) hq₂_swap01
      (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z))

  have hent_swap12 : ∀ {α : Type v} [DecidableEq α] (f : G → G → G → G → α),
      ent q₂ (fun z => f (qC z) (qB z) (qW₂ z) (qW₁ z)) =
        ent q₂ (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z)) := by
    intro α _ f
    exact ent_comp_invol swap12 (fun ⟨⟨_, _⟩, _⟩ => rfl) hq₂_swap12
      (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z))

  have hent_swap02 : ∀ {α : Type v} [DecidableEq α] (f : G → G → G → G → α),
      ent q₂ (fun z => f (qC z) (qW₂ z) (qW₁ z) (qB z)) =
        ent q₂ (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z)) := by
    intro α _ f
    have hsupp : ∀ z : Ω₂D IA IB, q₂ z ≠ 0 →
        f (qC z) (qW₂ z) (qW₁ z) (qB z) =
          f (qC (swap02 z)) (qB (swap02 z)) (qW₁ (swap02 z)) (qW₂ (swap02 z)) := by
      intro z hz
      obtain ⟨_, hc2⟩ := hq₂_supp z hz
      dsimp only [swap02, qC, qB, qW₁, qW₂]
      rw [congrArg Subtype.val hc2]
    rw [ent_eq_of_eq_on_support _ _ hsupp]
    exact ent_comp_invol swap02 (fun ⟨⟨_, _⟩, _⟩ => rfl) hq₂_swap02
      (fun z => f (qC z) (qB z) (qW₁ z) (qW₂ z))

  -- Basic marginal entropies on `q₂`
  have hent_qB : ent q₂ qB = b := by
    rw [← hent_B₀]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => x.1.2.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.2.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qW₁ : ent q₂ qW₁ = b := by
    rw [← hent_qB]
    exact hent_swap01 (fun _ b _ _ => b)

  have hent_qCB_sum : ent q₂ (fun z => qC z + qB z) = h := by
    rw [← hent_sum₀]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => x.1.1.1 + x.1.2.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1 + q.2.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qCW₁_sum : ent q₂ (fun z => qC z + qW₁ z) = h := by
    rw [← hent_qCB_sum]
    exact hent_swap01 (fun c b _ _ => c + b)

  have hent_qC3B : ent q₂ (fun z => qC z + 3 • qB z) = t := by
    rw [← hent_target₀]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A
      (fun x : Ω₁D IA IB => x.1.1.1 + 3 • x.1.2.1)
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => q.1.1 + 3 • q.2.1)
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qBC : ent q₂ (fun z => (qB z, qC z)) = j := by
    have hinj : Function.Injective (fun q : Ω₀D IA IB => (q.2.1, q.1.1)) := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Prod.ext_iff.mp heq with ⟨hb, ha⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← hent_p₀, ← ent_comp_injective p₀ id hinj]
    have hm1 := massOf_fiberProd_fst hq₁_prob hmarg_q₁_A (fun x : Ω₁D IA IB => (x.1.2.1, x.1.1.1))
    have hm2 := massOf_fiberProd_fst (Z₁ := ZA) (Z₂ := ZA) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀D IA IB => (q.2.1, q.1.1))
    exact ent_eq_of_massOf_eq (fun g => (hm1 g).trans (hm2 g))

  have hent_qBCW₁ : ent q₂ (fun z => (qB z, qC z, qW₁ z)) = 2 * j - a := by
    have hq₁_eq : ent q₂ (fun z => z.1) = 2 * j - a := by
      rw [← hent_q₁]
      exact ent_eq_of_massOf_eq (massOf_fiberProd_fst hq₁_prob hmarg_q₁_A id)
    rw [← hq₁_eq]
    refine le_antisymm ?_ ?_
    · refine ent_le_of_det_on_support hq₂_prob (fun z => z.1) (fun z => (qB z, qC z, qW₁ z)) ?_
      intro z₁ z₂ _ _ h1
      dsimp only [qB, qC, qW₁]
      rw [h1]
    · refine ent_le_of_det_on_support hq₂_prob (fun z => (qB z, qC z, qW₁ z)) (fun z => z.1) ?_
      intro z₁ z₂ hz₁ hz₂ heq
      obtain ⟨hc1₁, _⟩ := hq₂_supp z₁ hz₁
      obtain ⟨hc1₂, _⟩ := hq₂_supp z₂ hz₂
      rcases Prod.ext_iff.mp heq with ⟨hb, hcw⟩
      rcases Prod.ext_iff.mp hcw with ⟨hc, hw1⟩
      dsimp only [qB, qC, qW₁] at hb hc hw1
      have hc_sub : z₁.1.1.1 = z₂.1.1.1 := Subtype.ext hc
      exact Prod.ext (Prod.ext hc_sub (Subtype.ext hb))
        (Prod.ext (hc1₁.symm.trans (hc_sub.trans hc1₂)) (Subtype.ext hw1))

  have hent_qBCW₂ : ent q₂ (fun z => (qB z, qC z, qW₂ z)) = 2 * j - a := by
    rw [← hent_qBCW₁]
    exact hent_swap12 (fun c b w1 _ => (b, c, w1))

  -- Helper: any map determining `(qB, qC, qW₁, qW₂)` on support of `q₂` has entropy `≥ 3j - 2a`
  have hfull_le : ∀ {α : Type v} [DecidableEq α] (X : Ω₂D IA IB → α),
      (∀ z₁ z₂ : Ω₂D IA IB, q₂ z₁ ≠ 0 → q₂ z₂ ≠ 0 → X z₁ = X z₂ →
        qC z₁ = qC z₂ ∧ qB z₁ = qB z₂ ∧ qW₁ z₁ = qW₁ z₂ ∧ qW₂ z₁ = qW₂ z₂) →
      3 * j - 2 * a ≤ ent q₂ X := by
    intro α _ X hdet
    rw [← hent_q₂]
    refine ent_le_of_det_on_support hq₂_prob X id ?_
    intro z₁ z₂ hz₁ hz₂ hX
    obtain ⟨hc1₁, hc2₁⟩ := hq₂_supp z₁ hz₁
    obtain ⟨hc1₂, hc2₂⟩ := hq₂_supp z₂ hz₂
    obtain ⟨hc, hb, hw1, hw2⟩ := hdet z₁ z₂ hz₁ hz₂ hX
    have hc_sub : z₁.1.1.1 = z₂.1.1.1 := Subtype.ext hc
    exact Prod.ext
      (Prod.ext (Prod.ext hc_sub (Subtype.ext hb))
        (Prod.ext (hc1₁.symm.trans (hc_sub.trans hc1₂)) (Subtype.ext hw1)))
      (Prod.ext (hc2₁.symm.trans (hc_sub.trans hc2₂)) (Subtype.ext hw2))

  -- Canonical intermediate entropies on `q₂`
  let x_BW := ent q₂ (fun z => (qB z, qW₁ z))
  let x_B_CW := ent q₂ (fun z => (qB z, qC z + qW₁ z))
  let x_CB_CW := ent q₂ (fun z => (qC z + qB z, qC z + qW₁ z))
  let x_diff := ent q₂ (fun z => qW₁ z - qB z)
  let x_CB_WWp := ent q₂ (fun z => (qC z + qB z, qW₁ z - qW₂ z))
  let x_B_CW_CWp := ent q₂ (fun z => (qB z, qC z + qW₁ z, qC z + qW₂ z))
  let x_BC_WWp := ent q₂ (fun z => (qB z, qC z, qW₁ z - qW₂ z))
  let x_B_W_CWp := ent q₂ (fun z => (qB z, qW₁ z, qC z + qW₂ z))
  let x_CB_W2B_CWp := ent q₂ (fun z => (qC z + qB z, qW₁ z - 2 • qB z, qC z + qW₂ z))
  let x_CB_WBWp := ent q₂ (fun z => (qC z + qB z, qW₁ z - qB z - qW₂ z))
  let x_C3B_W2B := ent q₂ (fun z => (qC z + 3 • qB z, qW₁ z - 2 • qB z))
  let x_C3B_CW_Wp2B := ent q₂ (fun z => (qC z + 3 • qB z, qC z + qW₁ z, qW₂ z - 2 • qB z))
  let x_W2B_CWp := ent q₂ (fun z => (qW₁ z - 2 • qB z, qC z + qW₂ z))
  let x_CW_WBWp := ent q₂ (fun z => (qC z + qW₁ z, qW₁ z - qB z - qW₂ z))

  -- `S₃` symmetry equalities on `q₂`
  have hsym_B_CWp : ent q₂ (fun z => (qB z, qC z + qW₂ z)) = x_B_CW :=
    hent_swap12 (fun c b w1 _ => (b, c + w1))
  have hsym_CB_W : ent q₂ (fun z => (qC z + qB z, qW₁ z)) = x_B_CW := by
    rw [ent_pair_comm]
    exact hent_swap01 (fun c b w1 _ => (b, c + w1))
  have hsym_CB_Wp : ent q₂ (fun z => (qC z + qB z, qW₂ z)) = x_B_CW := by
    rw [← hsym_CB_W]
    exact hent_swap12 (fun c b w1 _ => (c + b, w1))
  have hsym_CB_CWp : ent q₂ (fun z => (qC z + qB z, qC z + qW₂ z)) = x_CB_CW :=
    hent_swap12 (fun c b w1 _ => (c + b, c + w1))
  have hsym_WWp : ent q₂ (fun z => qW₁ z - qW₂ z) = x_diff :=
    hent_swap02 (fun _ b w1 _ => w1 - b)
  have hsym_C3B_Wp2B : ent q₂ (fun z => (qC z + 3 • qB z, qW₂ z - 2 • qB z)) = x_C3B_W2B :=
    hent_swap12 (fun c b w1 _ => (c + 3 • b, w1 - 2 • b))
  have hsym_CW_Wp2B : ent q₂ (fun z => (qC z + qW₁ z, qW₂ z - 2 • qB z)) = x_W2B_CWp := by
    rw [ent_pair_comm]
    exact hent_swap12 (fun c b w1 w2 => (w1 - 2 • b, c + w2))
  have hsym_CB_W_Wp : ent q₂ (fun z => (qC z + qB z, qW₁ z, qW₂ z)) = x_B_W_CWp := by
    have hrot : ent q₂ (fun z => (qC z + qB z, qW₁ z, qW₂ z)) =
        ent q₂ (fun z => (qW₂ z, qW₁ z, qC z + qB z)) := by
      refine ent_comp_injective q₂ (fun z => (qW₂ z, qW₁ z, qC z + qB z))
        (f := fun p : G × G × G => (p.2.2, p.2.1, p.1)) ?_
      intro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hw, hvu⟩
      rcases Prod.ext_iff.mp hvu with ⟨hv, hu⟩
      exact Prod.ext hu (Prod.ext hv hw)
    rw [hrot]
    exact hent_swap02 (fun c b w1 w2 => (b, w1, c + w2))
  have hsym_CB_CW_Wp : ent q₂ (fun z => (qC z + qB z, qC z + qW₁ z, qW₂ z)) = x_B_CW_CWp := by
    have hrot : ent q₂ (fun z => (qC z + qB z, qC z + qW₁ z, qW₂ z)) =
        ent q₂ (fun z => (qW₂ z, qC z + qW₁ z, qC z + qB z)) := by
      refine ent_comp_injective q₂ (fun z => (qW₂ z, qC z + qW₁ z, qC z + qB z))
        (f := fun p : G × G × G => (p.2.2, p.2.1, p.1)) ?_
      intro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hw, hvu⟩
      rcases Prod.ext_iff.mp hvu with ⟨hv, hu⟩
      exact Prod.ext hu (Prod.ext hv hw)
    rw [hrot]
    exact hent_swap02 (fun c b w1 w2 => (b, c + w1, c + w2))

  -- Inequality 1 (`w = 1`): `H(B, W₁) ≤ H(B) + H(W₁)`
  have h_BW : x_BW ≤ 2 * b := by
    have := ent_pair_le hq₂_prob qB qW₁
    linarith

  -- Inequality 2 (`w = 8`): `H(B, C + W₁) ≤ H(B) + H(C + W₁)`
  have h_s1 : x_B_CW ≤ b + h := by
    have := ent_pair_le hq₂_prob qB (fun z => qC z + qW₁ z)
    linarith

  -- Inequality 3 (`w = 2`): `H(C + B, C + W₁) ≤ H(C + B) + H(C + W₁)`
  have h_s2 : x_CB_CW ≤ 2 * h := by
    have := ent_pair_le hq₂_prob (fun z => qC z + qB z) (fun z => qC z + qW₁ z)
    linarith

  -- Inequality 4 (`w = 1`): `H(C + B, W₁ - W₂) ≤ H(C + B) + H(W₁ - W₂)`
  have h_s3 : x_CB_WWp ≤ h + x_diff := by
    have := ent_pair_le hq₂_prob (fun z => qC z + qB z) (fun z => qW₁ z - qW₂ z)
    linarith

  -- Inequality 5 (`w = 3`): `H(B, C + W₁, C + W₂) + H(B) ≤ H(B, C + W₁) + H(B, C + W₂)`
  have h_s4 : x_B_CW_CWp + b ≤ 2 * x_B_CW := by
    have hcs := ent_cond_subadd hq₂_prob (fun z => qC z + qW₁ z) (fun z => qC z + qW₂ z) qB
    have h1 : ent q₂ (fun z => (qC z + qW₁ z, qC z + qW₂ z, qB z)) = x_B_CW_CWp := by
      refine ent_comp_injective q₂ (fun z => (qB z, qC z + qW₁ z, qC z + qW₂ z))
        (f := fun p : G × G × G => (p.2.1, p.2.2, p.1)) ?_
      intro ⟨b₁, u₁, v₁⟩ ⟨b₂, u₂, v₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hu, hvb⟩
      rcases Prod.ext_iff.mp hvb with ⟨hv, hb⟩
      exact Prod.ext hb (Prod.ext hu hv)
    have h2 : ent q₂ (fun z => (qC z + qW₁ z, qB z)) = x_B_CW := ent_pair_comm q₂ _ _
    have h3 : ent q₂ (fun z => (qC z + qW₂ z, qB z)) = x_B_CW := by
      rw [ent_pair_comm]; exact hsym_B_CWp
    linarith

  -- Inequality 6 (`w = 1`): `H(B, C, W₁, W₂) + H(C + 3B, W₂ - 2B) ≤ H(B, C, W₂) + H(C + 3B, C + W₁, W₂ - 2B)`
  have h_top : (3 * j - 2 * a) + x_C3B_W2B ≤ (2 * j - a) + x_C3B_CW_Wp2B := by
    let U : Ω₂D IA IB → G × G × G := fun z => (qB z, qC z, qW₂ z)
    let V : Ω₂D IA IB → G := fun z => qC z + qW₁ z
    have hcond := ent_cond_comp_le hq₂_prob U V
      (fun u : G × G × G => (u.2.1 + 3 • u.1, u.2.2 - 2 • u.1))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (U z, V z)) := by
      refine hfull_le (fun z => (U z, V z)) ?_
      intro z₁ z₂ _ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hu, hcw⟩
      rcases Prod.ext_iff.mp hu with ⟨hb, hcw2⟩
      rcases Prod.ext_iff.mp hcw2 with ⟨hc, hw2⟩
      dsimp only [U, V] at hb hc hw2 hcw
      rw [hc] at hcw
      exact ⟨hc, hb, add_left_cancel hcw, hw2⟩
    have hgV : ent q₂ (fun z => ((qC z + 3 • qB z, qW₂ z - 2 • qB z), V z)) = x_C3B_CW_Wp2B := by
      refine ent_comp_injective q₂ (fun z => (qC z + 3 • qB z, qC z + qW₁ z, qW₂ z - 2 • qB z))
        (f := fun p : G × G × G => ((p.1, p.2.2), p.2.1)) ?_
      intro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨huw, hv⟩
      rcases Prod.ext_iff.mp huw with ⟨hu, hw⟩
      exact Prod.ext hu (Prod.ext hv hw)
    linarith

  -- Inequality 7 (`w = 1`): `H(B, C, W₁ - W₂) + H(C + B) ≤ H(B, C) + H(C + B, W₁ - W₂)`
  have h_s5 : x_BC_WWp + h ≤ j + x_CB_WWp := by
    let U : Ω₂D IA IB → G × G := fun z => (qB z, qC z)
    let V : Ω₂D IA IB → G := fun z => qW₁ z - qW₂ z
    have hcond := ent_cond_comp_le hq₂_prob U V (fun u : G × G => u.2 + u.1)
    have hUV : ent q₂ (fun z => (U z, V z)) = x_BC_WWp := by
      refine ent_comp_injective q₂ (fun z => (qB z, qC z, qW₁ z - qW₂ z))
        (f := fun p : G × G × G => ((p.1, p.2.1), p.2.2)) ?_
      intro ⟨b₁, c₁, d₁⟩ ⟨b₂, c₂, d₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hbc, hd⟩
      rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
      exact Prod.ext hb (Prod.ext hc hd)
    linarith

  -- Inequality 8 (`w = 1`): `H(C + B, W₁, W₂) + H(C + B) ≤ H(C + B, W₁) + H(C + B, W₂)`
  have h_s6 : x_B_W_CWp + h ≤ 2 * x_B_CW := by
    have hcs := ent_cond_subadd hq₂_prob qW₁ qW₂ (fun z => qC z + qB z)
    have h1 : ent q₂ (fun z => (qW₁ z, qW₂ z, qC z + qB z)) = x_B_W_CWp := by
      rw [← hsym_CB_W_Wp]
      refine ent_comp_injective q₂ (fun z => (qC z + qB z, qW₁ z, qW₂ z))
        (f := fun p : G × G × G => (p.2.1, p.2.2, p.1)) ?_
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hb, hca⟩
      rcases Prod.ext_iff.mp hca with ⟨hc, ha⟩
      exact Prod.ext ha (Prod.ext hb hc)
    have h2 : ent q₂ (fun z => (qW₁ z, qC z + qB z)) = x_B_CW := by
      rw [ent_pair_comm]; exact hsym_CB_W
    have h3 : ent q₂ (fun z => (qW₂ z, qC z + qB z)) = x_B_CW := by
      rw [ent_pair_comm]; exact hsym_CB_Wp
    linarith

  -- Inequality 9 (`w = 1`): `H(C + B, W₁ - 2B, C + W₂) + H(C + B) ≤ H(C + B, C + W₂) + H(C + B, W₁ - B - W₂)`
  have h_s7 : x_CB_W2B_CWp + h ≤ x_CB_CW + x_CB_WBWp := by
    have hcs := ent_cond_subadd hq₂_prob
      (fun z => qC z + qW₂ z) (fun z => qW₁ z - qB z - qW₂ z) (fun z => qC z + qB z)
    have h1 : ent q₂ (fun z => (qC z + qW₂ z, qW₁ z - qB z - qW₂ z, qC z + qB z)) = x_CB_W2B_CWp := by
      have hid : (fun z : Ω₂D IA IB => (qC z + qB z, qW₁ z - 2 • qB z, qC z + qW₂ z)) =
          (fun z : Ω₂D IA IB =>
            (qC z + qB z, (qW₁ z - qB z - qW₂ z) + ((qC z + qW₂ z) - (qC z + qB z)),
              qC z + qW₂ z)) := by
        funext z; refine Prod.ext rfl (Prod.ext ?_ rfl); abel_nf
      rw [show x_CB_W2B_CWp = ent q₂ (fun z => (qC z + qB z, qW₁ z - 2 • qB z, qC z + qW₂ z)) from rfl,
        hid]
      symm
      refine ent_comp_injective q₂
        (fun z => (qC z + qW₂ z, qW₁ z - qB z - qW₂ z, qC z + qB z))
        (f := fun p : G × G × G => (p.2.2, p.2.1 + (p.1 - p.2.2), p.1)) ?_
      intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hz, hmidx⟩
      rcases Prod.ext_iff.mp hmidx with ⟨hmid, hx⟩
      dsimp only at hz hmid hx
      rw [hx, hz] at hmid
      exact Prod.ext hx (Prod.ext (add_right_cancel hmid) hz)
    have h2 : ent q₂ (fun z => (qC z + qW₂ z, qC z + qB z)) = x_CB_CW := by
      rw [ent_pair_comm]; exact hsym_CB_CWp
    have h3 : ent q₂ (fun z => (qW₁ z - qB z - qW₂ z, qC z + qB z)) = x_CB_WBWp :=
      ent_pair_comm q₂ _ _
    linarith

  -- Inequality 10 (`w = 1`): `H(B, C, W₁) + H(C + 3B) ≤ H(B, C) + H(C + 3B, W₁ - 2B)`
  have h_s8 : (2 * j - a) + t ≤ j + x_C3B_W2B := by
    let U : Ω₂D IA IB → G × G := fun z => (qB z, qC z)
    let V : Ω₂D IA IB → G := fun z => qW₁ z - 2 • qB z
    have hcond := ent_cond_comp_le hq₂_prob U V (fun u : G × G => u.2 + 3 • u.1)
    have hUV : ent q₂ (fun z => (U z, V z)) = 2 * j - a := by
      rw [← hent_qBCW₁]
      refine ent_comp_injective q₂ (fun z => (qB z, qC z, qW₁ z))
        (f := fun p : G × G × G => ((p.1, p.2.1), p.2.2 - 2 • p.1)) ?_
      intro ⟨b₁, c₁, w₁⟩ ⟨b₂, c₂, w₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hbc, hwb⟩
      rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
      dsimp only at hb hc hwb
      rw [hb] at hwb
      exact Prod.ext hb (Prod.ext hc (sub_left_inj.mp hwb))
    linarith

  -- Inequality 11 (`w = 1`): `H(C + 3B, C + W₁, W₂ - 2B) + H(C + W₁) ≤ H(C + W₁, W₂ - 2B) + H(C + W₁, W₁ - B - W₂)`
  have h_s9 : x_C3B_CW_Wp2B + h ≤ x_W2B_CWp + x_CW_WBWp := by
    have hcs := ent_cond_subadd hq₂_prob
      (fun z => qW₂ z - 2 • qB z) (fun z => qW₁ z - qB z - qW₂ z) (fun z => qC z + qW₁ z)
    have h1 : ent q₂ (fun z => (qW₂ z - 2 • qB z, qW₁ z - qB z - qW₂ z, qC z + qW₁ z)) =
        x_C3B_CW_Wp2B := by
      have hid : (fun z : Ω₂D IA IB => (qC z + 3 • qB z, qC z + qW₁ z, qW₂ z - 2 • qB z)) =
          (fun z : Ω₂D IA IB =>
            ((qC z + qW₁ z) - (qW₂ z - 2 • qB z) - (qW₁ z - qB z - qW₂ z),
              qC z + qW₁ z, qW₂ z - 2 • qB z)) := by
        funext z; refine Prod.ext ?_ rfl; abel_nf
      rw [show x_C3B_CW_Wp2B = ent q₂ (fun z => (qC z + 3 • qB z, qC z + qW₁ z, qW₂ z - 2 • qB z)) from rfl,
        hid]
      symm
      refine ent_comp_injective q₂
        (fun z => (qW₂ z - 2 • qB z, qW₁ z - qB z - qW₂ z, qC z + qW₁ z))
        (f := fun p : G × G × G => (p.2.2 - p.1 - p.2.1, p.2.2, p.1)) ?_
      intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hfirst, hzx⟩
      rcases Prod.ext_iff.mp hzx with ⟨hz, hx⟩
      dsimp only at hfirst hz hx
      rw [hx, hz] at hfirst
      exact Prod.ext hx (Prod.ext (sub_right_inj.mp hfirst) hz)
    have h2 : ent q₂ (fun z => (qW₂ z - 2 • qB z, qC z + qW₁ z)) = x_W2B_CWp := by
      rw [ent_pair_comm]; exact hsym_CW_Wp2B
    have h3 : ent q₂ (fun z => (qW₁ z - qB z - qW₂ z, qC z + qW₁ z)) = x_CW_WBWp :=
      ent_pair_comm q₂ _ _
    linarith

  -- Inequality 12 (`w = 1`): `H(B, C, W₁) + H(W₁ - B) ≤ H(C + B, C + W₁) + H(B, W₁)`
  have h_s10 : (2 * j - a) + x_diff ≤ x_CB_CW + x_BW := by
    let U : Ω₂D IA IB → G × G := fun z => (qC z + qB z, qC z + qW₁ z)
    let V : Ω₂D IA IB → G × G := fun z => (qB z, qW₁ z)
    have hcond := ent_cond_comp_le hq₂_prob U V (fun u : G × G => u.2 - u.1)
    have hUV : ent q₂ (fun z => (U z, V z)) = 2 * j - a := by
      rw [← hent_qBCW₁]
      refine ent_comp_injective q₂ (fun z => (qB z, qC z, qW₁ z))
        (f := fun p : G × G × G => ((p.2.1 + p.1, p.2.1 + p.2.2), (p.1, p.2.2))) ?_
      intro ⟨b₁, c₁, w₁⟩ ⟨b₂, c₂, w₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hcb, _⟩
      rcases Prod.ext_iff.mp hv with ⟨hb, hw⟩
      dsimp only at hcb hb hw
      rw [hb] at hcb
      exact Prod.ext hb (Prod.ext (add_right_cancel hcb) hw)
    have hg_id : ∀ z : Ω₂D IA IB, (U z).2 - (U z).1 = qW₁ z - qB z := by
      intro z; change (qC z + qW₁ z) - (qC z + qB z) = qW₁ z - qB z; abel
    have hgV : ent q₂ (fun z => ((U z).2 - (U z).1, V z)) = x_BW := by
      simp_rw [hg_id]
      refine ent_comp_injective q₂ V (f := fun p : G × G => (p.2 - p.1, p)) ?_
      intro _ _ he; exact (Prod.ext_iff.mp he).2
    change ent q₂ (fun z => (U z, V z)) - ent q₂ U ≤
      ent q₂ (fun z => ((U z).2 - (U z).1, V z)) - ent q₂ (fun z => (U z).2 - (U z).1) at hcond
    rw [hUV, hgV] at hcond
    simp_rw [hg_id] at hcond
    linarith

  -- Inequality 13 (`w = 1`): `H(B, C, W₁, W₂) + H(W₁ - 2B, C + W₂) ≤ H(B, W₁, C + W₂) + H(C + B, W₁ - 2B, C + W₂)`
  have h_s11 : (3 * j - 2 * a) + x_W2B_CWp ≤ x_B_W_CWp + x_CB_W2B_CWp := by
    let U : Ω₂D IA IB → G × G × G := fun z => (qB z, qW₁ z, qC z + qW₂ z)
    let V : Ω₂D IA IB → G := fun z => qC z + qB z
    have hcond := ent_cond_comp_le hq₂_prob U V
      (fun u : G × G × G => (u.2.1 - 2 • u.1, u.2.2))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (U z, V z)) := by
      refine hfull_le (fun z => (U z, V z)) ?_
      intro z₁ z₂ _ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hu, hcb⟩
      rcases Prod.ext_iff.mp hu with ⟨hb, hw1cw2⟩
      rcases Prod.ext_iff.mp hw1cw2 with ⟨hw1, hcw2⟩
      dsimp only [U, V] at hb hw1 hcw2 hcb
      rw [hb] at hcb
      have hc : qC z₁ = qC z₂ := add_right_cancel hcb
      rw [hc] at hcw2
      exact ⟨hc, hb, hw1, add_left_cancel hcw2⟩
    have hgV : ent q₂ (fun z => ((qW₁ z - 2 • qB z, qC z + qW₂ z), V z)) = x_CB_W2B_CWp := by
      refine ent_comp_injective q₂ (fun z => (qC z + qB z, qW₁ z - 2 • qB z, qC z + qW₂ z))
        (f := fun p : G × G × G => ((p.2.1, p.2.2), p.1)) ?_
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ he
      rcases Prod.ext_iff.mp he with ⟨hbc, ha⟩
      rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
      exact Prod.ext ha (Prod.ext hb hc)
    linarith

  -- Inequality 14 (`w = 1`): `H(B, C, W₁, W₂) + H(C + B, W₁ - B - W₂) ≤ H(C + B, C + W₁, W₂) + H(B, C, W₁ - W₂)`
  have h_s12 : (3 * j - 2 * a) + x_CB_WBWp ≤ x_B_CW_CWp + x_BC_WWp := by
    let U : Ω₂D IA IB → G × G × G := fun z => (qC z + qB z, qC z + qW₁ z, qW₂ z)
    let V : Ω₂D IA IB → G × G × G := fun z => (qB z, qC z, qW₁ z - qW₂ z)
    have hcond := ent_cond_comp_le hq₂_prob U V
      (fun u : G × G × G => (u.1, u.2.1 - u.1 - u.2.2))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (U z, V z)) := by
      refine hfull_le (fun z => (U z, V z)) ?_
      intro z₁ z₂ _ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨_, hcw1w2⟩
      rcases Prod.ext_iff.mp hcw1w2 with ⟨hcw1, hw2⟩
      rcases Prod.ext_iff.mp hv with ⟨hb, hcd⟩
      rcases Prod.ext_iff.mp hcd with ⟨hc, _⟩
      dsimp only [U, V] at hcw1 hw2 hb hc
      rw [hc] at hcw1
      exact ⟨hc, hb, add_left_cancel hcw1, hw2⟩
    have hg_id : ∀ z : Ω₂D IA IB, ((U z).1, (U z).2.1 - (U z).1 - (U z).2.2) =
        (qC z + qB z, qW₁ z - qB z - qW₂ z) := by
      intro z
      refine Prod.ext rfl ?_
      change (qC z + qW₁ z) - (qC z + qB z) - qW₂ z = qW₁ z - qB z - qW₂ z
      abel
    have hgV : ent q₂ (fun z => (((U z).1, (U z).2.1 - (U z).1 - (U z).2.2), V z)) = x_BC_WWp := by
      simp_rw [hg_id]
      have hid : (fun z : Ω₂D IA IB => ((qC z + qB z, qW₁ z - qB z - qW₂ z), V z)) =
          (fun z => (((V z).2.1 + (V z).1, (V z).2.2 - (V z).1), V z)) := by
        funext z
        refine Prod.ext (Prod.ext rfl ?_) rfl
        change qW₁ z - qB z - qW₂ z = (qW₁ z - qW₂ z) - qB z
        abel
      rw [hid]
      refine ent_comp_injective q₂ V
        (f := fun p : G × G × G => ((p.2.1 + p.1, p.2.2 - p.1), p)) ?_
      intro _ _ he; exact (Prod.ext_iff.mp he).2
    change ent q₂ (fun z => (U z, V z)) - ent q₂ U ≤
      ent q₂ (fun z => (((U z).1, (U z).2.1 - (U z).1 - (U z).2.2), V z)) -
        ent q₂ (fun z => ((U z).1, (U z).2.1 - (U z).1 - (U z).2.2)) at hcond
    rw [hgV, hsym_CB_CW_Wp] at hcond
    simp_rw [hg_id] at hcond
    linarith

  -- Inequality 15 (`w = 1`): `H(B, C, W₁, W₂) + H(C + W₁, W₁ - B - W₂) ≤ H(C + B, C + W₁, W₂) + H(B, C + W₁, C + W₂)`
  have h_s13 : (3 * j - 2 * a) + x_CW_WBWp ≤ 2 * x_B_CW_CWp := by
    let U : Ω₂D IA IB → G × G × G := fun z => (qC z + qB z, qC z + qW₁ z, qW₂ z)
    let V : Ω₂D IA IB → G × G × G := fun z => (qB z, qC z + qW₁ z, qC z + qW₂ z)
    have hcond := ent_cond_comp_le hq₂_prob U V
      (fun u : G × G × G => (u.2.1, u.2.1 - u.1 - u.2.2))
    have hUV : 3 * j - 2 * a ≤ ent q₂ (fun z => (U z, V z)) := by
      refine hfull_le (fun z => (U z, V z)) ?_
      intro z₁ z₂ _ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      rcases Prod.ext_iff.mp hu with ⟨hcb, hcw1w2⟩
      rcases Prod.ext_iff.mp hcw1w2 with ⟨hcw1, hw2⟩
      rcases Prod.ext_iff.mp hv with ⟨hb, _⟩
      dsimp only [U, V] at hcb hcw1 hw2 hb
      rw [hb] at hcb
      have hc : qC z₁ = qC z₂ := add_right_cancel hcb
      rw [hc] at hcw1
      exact ⟨hc, hb, add_left_cancel hcw1, hw2⟩
    have hg_id : ∀ z : Ω₂D IA IB, ((U z).2.1, (U z).2.1 - (U z).1 - (U z).2.2) =
        (qC z + qW₁ z, qW₁ z - qB z - qW₂ z) := by
      intro z
      refine Prod.ext rfl ?_
      change (qC z + qW₁ z) - (qC z + qB z) - qW₂ z = qW₁ z - qB z - qW₂ z
      abel
    have hgV : ent q₂ (fun z => (((U z).2.1, (U z).2.1 - (U z).1 - (U z).2.2), V z)) =
        x_B_CW_CWp := by
      simp_rw [hg_id]
      have hid : (fun z : Ω₂D IA IB => ((qC z + qW₁ z, qW₁ z - qB z - qW₂ z), V z)) =
          (fun z => (((V z).2.1, (V z).2.1 - (V z).2.2 - (V z).1), V z)) := by
        funext z
        refine Prod.ext (Prod.ext rfl ?_) rfl
        change qW₁ z - qB z - qW₂ z = (qC z + qW₁ z) - (qC z + qW₂ z) - qB z
        abel
      rw [hid]
      refine ent_comp_injective q₂ V
        (f := fun p : G × G × G => ((p.2.1, p.2.1 - p.2.2 - p.1), p)) ?_
      intro _ _ he; exact (Prod.ext_iff.mp he).2
    change ent q₂ (fun z => (U z, V z)) - ent q₂ U ≤
      ent q₂ (fun z => (((U z).2.1, (U z).2.1 - (U z).1 - (U z).2.2), V z)) -
        ent q₂ (fun z => ((U z).2.1, (U z).2.1 - (U z).1 - (U z).2.2)) at hcond
    rw [hgV, hsym_CB_CW_Wp] at hcond
    simp_rw [hg_id] at hcond
    linarith

  -- Combine all 15 inequalities with exact integer weights `(1, 8, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1)`
  linarith

/-- **Unconditional selector-free `25/13` inequality** on **every** abelian group `G`:
`13 * H(A + 3 • B) ≤ 9 * H(A) + 7 * H(B) + 9 * H(A + B)`. -/
theorem add_three_nsmul_twenty_five_thirteen_ent_le {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    13 * ent w (fun ω => A ω + 3 • B ω) ≤
      9 * ent w A + 7 * ent w B + 9 * ent w (fun ω => A ω + B ω) := by
  have hw_ineq := add_three_nsmul_weighted_twenty_five_ent_le hw A B
  have hle : ent w (fun ω => A ω + 3 • B ω) ≤ ent w (fun ω => (A ω, B ω)) :=
    ent_comp_le hw (fun ω => (A ω, B ω)) (fun q => q.1 + 3 • q.2)
  linarith

/-- **Unconditional selector-free `25/13` `max`-form inequality** on **every** abelian group `G`:
`13 * H(A + 3 • B) ≤ 25 * max(H(A), H(B), H(A + B))`. -/
theorem add_three_nsmul_max_twenty_five_thirteen_ent_le {Ω G : Type*} [Fintype Ω]
    [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : IsProb w) (A B : Ω → G) :
    13 * ent w (fun ω => A ω + 3 • B ω) ≤
      25 * max (ent w A) (max (ent w B) (ent w (fun ω => A ω + B ω))) := by
  have hmain := add_three_nsmul_twenty_five_thirteen_ent_le hw A B
  let Mmax := max (ent w A) (max (ent w B) (ent w (fun ω => A ω + B ω)))
  have h0 : ent w A ≤ Mmax := le_max_left _ _
  have h1 : ent w B ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => A ω + B ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **Sharpened characteristic-`11` weighted `25/13` slope `-3` inequality** on any `ZMod 11`-module `M`:
`12 * H(X, Y) + H(X - 3 • Y) ≤ 9 * H(X) + 9 * H(Y) + 7 * H(X + Y)`. -/
theorem slope_minus_three_weighted_twenty_five_mod_eleven {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → M) :
    12 * ent w (fun ω => (X ω, Y ω)) + ent w (fun ω => X ω - 3 • Y ω) ≤
      9 * ent w X + 9 * ent w Y + 7 * ent w (fun ω => X ω + Y ω) := by
  let A : Ω → M := fun ω => -(Y ω)
  let B : Ω → M := fun ω => X ω + Y ω
  have hmain := add_three_nsmul_weighted_twenty_five_ent_le hw A B
  have hinj_pair : Function.Injective (fun q : M × M => (-q.2, q.1 + q.2)) := by
    intro q₁ q₂ hq
    rcases Prod.ext_iff.mp hq with ⟨hneg, hadd⟩
    dsimp only at hneg hadd
    have hy : q₁.2 = q₂.2 := neg_injective hneg
    rw [hy] at hadd
    exact Prod.ext (add_right_cancel hadd) hy
  have hpair : ent w (fun ω => (A ω, B ω)) = ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_injective w (fun ω => (X ω, Y ω)) hinj_pair
  have hA : ent w A = ent w Y := ent_comp_injective w Y neg_injective
  have hsum : (fun ω => A ω + B ω) = X := by
    funext ω; change -(Y ω) + (X ω + Y ω) = X ω; abel
  have hinj3 : Function.Injective (fun v : M => (3 : ZMod 11) • v) :=
    smul_injective_of_left_inv' (c := (3 : ZMod 11)) (c_inv := (4 : ZMod 11)) (by decide)
  have htarget_id :
      (fun ω => A ω + 3 • B ω) = (fun ω => (3 : ZMod 11) • (X ω - 3 • Y ω)) := by
    funext ω
    change -(Y ω) + (3 : ℕ) • (X ω + Y ω) = (3 : ZMod 11) • (X ω - (3 : ℕ) • Y ω)
    rw [three_nsmul_eq_smul' (R := ZMod 11), three_nsmul_eq_smul' (R := ZMod 11)]
    have lhs_eq :
        -(Y ω) + (3 : ZMod 11) • (X ω + Y ω) =
          (3 : ZMod 11) • X ω + ((3 : ZMod 11) + (-1 : ZMod 11)) • Y ω := by
      calc -(Y ω) + (3 : ZMod 11) • (X ω + Y ω)
          = (-1 : ZMod 11) • Y ω + ((3 : ZMod 11) • X ω + (3 : ZMod 11) • Y ω) := by
              rw [neg_one_smul, smul_add]
        _ = (3 : ZMod 11) • X ω + ((3 : ZMod 11) + (-1 : ZMod 11)) • Y ω := by
              rw [add_smul]; abel
    have rhs_eq :
        (3 : ZMod 11) • (X ω - (3 : ZMod 11) • Y ω) =
          (3 : ZMod 11) • X ω + ((3 : ZMod 11) * (-(3 : ZMod 11))) • Y ω := by
      rw [smul_sub, ← smul_smul, neg_smul, smul_neg, sub_eq_add_neg]
    rw [lhs_eq, rhs_eq]
    have hc : ((3 : ZMod 11) + (-1 : ZMod 11)) = (3 : ZMod 11) * (-(3 : ZMod 11)) := by decide
    rw [hc]
  have htarget : ent w (fun ω => A ω + 3 • B ω) = ent w (fun ω => X ω - 3 • Y ω) := by
    rw [htarget_id]
    exact ent_comp_injective w (fun ω => X ω - 3 • Y ω) hinj3
  rw [hpair, hA, hsum, htarget] at hmain
  linarith

/-- **Sharpened `25/13` `max`-form slope `-3` upper bound on any `ZMod 11`-module**:
`13 * H(X - 3 • Y) ≤ 25 * max(H(X), H(Y), H(X + Y))`. -/
theorem slope_minus_three_max_twenty_five_mod_eleven {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : IsProb w) (X Y : Ω → M) :
    13 * ent w (fun ω => X ω - 3 • Y ω) ≤
      25 * max (ent w X) (max (ent w Y) (ent w (fun ω => X ω + Y ω))) := by
  have hw_ineq := slope_minus_three_weighted_twenty_five_mod_eleven hw X Y
  have hle : ent w (fun ω => X ω - 3 • Y ω) ≤ ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_le hw (fun ω => (X ω, Y ω)) (fun q => q.1 - 3 • q.2)
  let Mmax := max (ent w X) (max (ent w Y) (ent w (fun ω => X ω + Y ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w Y ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent w (fun ω => X ω + Y ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **Sharpened `25/13` `max`-form 4-AP upper bound on `𝔽_11^n = (Fin n → ZMod 11)`**:
`13 * H(X + 3 • D) ≤ 25 * max(H(X), H(X + D), H(X + 2 • D))` for every `n : ℕ`. -/
theorem four_ap_max_upper_twenty_five_eleven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : IsProb w) (X D : Ω → (Fin n → ZMod 11)) :
    13 * ent w (fun ω => X ω + 3 • D ω) ≤
      25 * max (ent w X) (max (ent w (fun ω => X ω + D ω))
        (ent w (fun ω => X ω + 2 • D ω))) := by
  have h2_smul : Function.Injective (fun v : Fin n → ZMod 11 => (2 : ZMod 11) • v) :=
    smul_injective_of_left_inv' (c := (2 : ZMod 11)) (c_inv := (6 : ZMod 11)) (by decide)
  have h2 : Function.Injective (fun v : Fin n → ZMod 11 => (2 : ℕ) • v) := by
    have heq : (fun v : Fin n → ZMod 11 => (2 : ℕ) • v) =
        (fun v : Fin n → ZMod 11 => (2 : ZMod 11) • v) := by
      funext v
      exact two_nsmul_eq_smul' (R := ZMod 11) v
    rw [heq]
    exact h2_smul
  let Y : Ω → (Fin n → ZMod 11) := fun ω => X ω + 2 • D ω
  have hw_ineq := slope_minus_three_weighted_twenty_five_mod_eleven hw X Y
  have hle : ent w (fun ω => X ω - 3 • Y ω) ≤ ent w (fun ω => (X ω, Y ω)) :=
    ent_comp_le hw (fun ω => (X ω, Y ω)) (fun q => q.1 - 3 • q.2)
  have hsum_id : (fun ω => X ω + Y ω) = (fun ω => (2 : ℕ) • (X ω + D ω)) := by
    funext ω; change X ω + (X ω + 2 • D ω) = (2 : ℕ) • (X ω + D ω); abel
  have hdiff_id : (fun ω => X ω - 3 • Y ω) = (fun ω => -((2 : ℕ) • (X ω + 3 • D ω))) := by
    funext ω; change X ω - 3 • (X ω + 2 • D ω) = -((2 : ℕ) • (X ω + 3 • D ω)); abel
  have hsum_ent : ent w (fun ω => X ω + Y ω) = ent w (fun ω => X ω + D ω) := by
    rw [hsum_id]
    exact ent_comp_injective w (fun ω => X ω + D ω) h2
  have hdiff_ent : ent w (fun ω => X ω - 3 • Y ω) = ent w (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective w (fun ω => X ω + 3 • D ω) (neg_injective.comp h2)
  rw [hsum_ent, hdiff_ent] at hw_ineq
  rw [hdiff_ent] at hle
  let Mmax := max (ent w X) (max (ent w (fun ω => X ω + D ω)) (ent w (fun ω => X ω + 2 • D ω)))
  have h0 : ent w X ≤ Mmax := le_max_left _ _
  have h1 : ent w (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2m : ent w (fun ω => X ω + 2 • D ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end TwentyFiveThirteen

end

end FourAP
