import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# C01 — Linear-Law Rank-Surcharge Theorem for `k`-Term Progressions

Formalizes Claim `C01` (`claims/C01-linear-rank-surcharge.md`).
-/

namespace FourAP

open Polynomial Submodule
open scoped BigOperators

noncomputable section

section Definitions

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Affine slope projection `(x, d) ↦ x + α • d`. -/
def projMap (α : F) : (V × V) →ₗ[F] V :=
  LinearMap.fst F V V + α • LinearMap.snd F V V

@[simp]
lemma projMap_apply (α : F) (p : V × V) : projMap (V := V) α p = p.1 + α • p.2 := rfl

/-- Projective slope projection `(x, d) ↦ c.1 • x + c.2 • d`. -/
def projForm (c : F × F) : (V × V) →ₗ[F] V :=
  c.1 • LinearMap.fst F V V + c.2 • LinearMap.snd F V V

@[simp]
lemma projForm_apply (c : F × F) (p : V × V) :
    projForm (V := V) c p = c.1 • p.1 + c.2 • p.2 := rfl

/-- Shear equivalence `(x, d) ↦ (x + α₀ • d, d)` translating `α₀` to `0`. -/
def shearEquiv (α₀ : F) : (V × V) ≃ₗ[F] (V × V) where
  toFun p := (p.1 + α₀ • p.2, p.2)
  map_add' p q := by ext <;> simp [smul_add, add_add_add_comm]
  map_smul' c p := by ext <;> simp [smul_add, smul_comm c α₀]
  invFun p := (p.1 - α₀ • p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
lemma projMap_sub_comp_shear (α α₀ : F) :
    (projMap (V := V) (α - α₀)).comp (shearEquiv (V := V) α₀).toLinearMap =
      projMap (V := V) α := by
  ext p <;> simp [shearEquiv, sub_smul, add_sub_cancel]

end Definitions

section NecessityCore

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Core nullity inequality when the distinguished map is `fst` (`α₀ = 0`) and the remaining
`ι`-indexed maps are `fst + (β j)⁻¹ • snd` for injective nonzero `β : ι → F`. -/
lemma nullity_sum_le_of_inv_slopes
    (hcard : 2 ≤ Fintype.card ι)
    (β : ι → F) (hβ_inj : Function.Injective β) (hβ_ne : ∀ j, β j ≠ 0)
    (W : Submodule F (V × V)) :
    (∑ j : ι, Module.finrank F
        (LinearMap.ker ((LinearMap.fst F V V).domRestrict W +
          (β j)⁻¹ • (LinearMap.snd F V V).domRestrict W))) ≤
      Module.finrank F (LinearMap.range ((LinearMap.fst F V V).domRestrict W)) +
        (Fintype.card ι - 1) *
          Module.finrank F (LinearMap.ker ((LinearMap.fst F V V).domRestrict W)) := by
  let π₀ : W →ₗ[F] V := (LinearMap.fst F V V).domRestrict W
  let π_aux : W →ₗ[F] V := (LinearMap.snd F V V).domRestrict W
  let K₀ : Submodule F (V × V) := (LinearMap.ker π₀).map W.subtype
  let K : ι → Submodule F (V × V) := fun j =>
    (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux)).map W.subtype
  have hK₀_rank : Module.finrank F K₀ = Module.finrank F (LinearMap.ker π₀) :=
    Submodule.finrank_map_subtype_eq W _
  have hK_rank : ∀ j : ι,
      Module.finrank F (K j) = Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux)) :=
    fun j => Submodule.finrank_map_subtype_eq W _
  suffices hmain :
      (∑ j : ι, Module.finrank F (K j)) ≤
        Module.finrank F (LinearMap.range π₀) + (Fintype.card ι - 1) * Module.finrank F K₀ by
    have hsum_eq :
        (∑ j : ι, Module.finrank F (K j)) =
          ∑ j : ι, Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux)) :=
      Finset.sum_congr rfl (fun j _ => hK_rank j)
    rw [hsum_eq, hK₀_rank] at hmain
    exact hmain
  have hu_mem : ∀ (j : ι) (u : K j), u.1 ∈ W ∧ u.1.1 + (β j)⁻¹ • u.1.2 = 0 := by
    intro j u
    rcases u.2 with ⟨w, hw, hw_eq⟩
    rw [← hw_eq]
    exact ⟨w.2, hw⟩
  let Ψ : (∀ j : ι, K j) →ₗ[F] V :=
    { toFun := fun w => ∑ j : ι, LinearMap.fst F V V (w j).1
      map_add' := fun w₁ w₂ => by
        change (∑ j : ι, LinearMap.fst F V V ((w₁ j).1 + (w₂ j).1)) = _
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        change (∑ j : ι, LinearMap.fst F V V (c • (w j).1)) = _
        simp [map_smul, Finset.smul_sum] }
  have hw_rel : ∀ (j : ι) (u : K j),
      LinearMap.snd F V V u.1 = -(β j) • LinearMap.fst F V V u.1 := by
    intro j u
    have hu : u.1.1 + (β j)⁻¹ • u.1.2 = 0 := (hu_mem j u).2
    have hmul := congrArg (fun v : V => β j • v) hu
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (hβ_ne j), one_smul, smul_zero] at hmul
    have hneg : u.1.2 = -(β j • u.1.1) := eq_neg_of_add_eq_zero_right hmul
    rw [← neg_smul] at hneg
    exact hneg
  let P : F[X] := ∏ i : ι, (X - C (β i))
  let L : ι → F[X] := fun j => ∏ i ∈ Finset.univ.erase j, (X - C (β i))
  have hL_mul : ∀ j : ι, (X - C (β j)) * L j = P := fun j =>
    Finset.mul_prod_erase Finset.univ (fun i => X - C (β i)) (Finset.mem_univ j)
  have hL_deg : ∀ j : ι, (L j).natDegree = Fintype.card ι - 1 := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (β i))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hL_eval_ne : ∀ j : ι, (L j).eval (β j) ≠ 0 := by
    intro j
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hij, _⟩
    simp [sub_ne_zero, hβ_inj.ne hij.symm]
  have hL_eval_eq_zero : ∀ {j r : ι}, r ≠ j → (L j).eval (β r) = 0 := by
    intro j r hrj
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩) (by simp)
  let z : ℕ → ((∀ j : ι, K j) →ₗ[F] (V × V)) := fun t =>
    { toFun := fun w => ∑ j : ι, ((L j).coeff t) • (w j).1
      map_add' := fun w₁ w₂ => by
        change (∑ j : ι, ((L j).coeff t) • ((w₁ j).1 + (w₂ j).1)) = _
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        change ((L j).coeff t) • (c • (w j).1) = c • (((L j).coeff t) • (w j).1)
        rw [smul_comm] }
  have hz_memW : ∀ (t : ℕ) (w : ∀ j : ι, K j), z t w ∈ W := by
    intro t w
    exact Submodule.sum_mem W (fun j _ => Submodule.smul_mem W _ (hu_mem j (w j)).1)
  have hz_zero : ∀ w : (∀ j : ι, K j),
      LinearMap.snd F V V (z 0 w) = (P.coeff 0) • (Ψ w) := by
    intro w
    change LinearMap.snd F V V (∑ j : ι, ((L j).coeff 0) • (w j).1) =
      (P.coeff 0) • (∑ j : ι, LinearMap.fst F V V (w j).1)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [LinearMap.map_smul, hw_rel j (w j), neg_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1
    have hc := congrArg (fun q : F[X] => q.coeff 0) (hL_mul j)
    simp only [sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, coeff_C_mul] at hc
    rw [mul_comm]
    exact hc
  have hz_step : ∀ (m : ℕ) (w : (∀ j : ι, K j)),
      LinearMap.snd F V V (z (m + 1) w) + LinearMap.fst F V V (z m w) =
        (P.coeff (m + 1)) • (Ψ w) := by
    intro m w
    change LinearMap.snd F V V (∑ j : ι, ((L j).coeff (m + 1)) • (w j).1) +
        LinearMap.fst F V V (∑ j : ι, ((L j).coeff m) • (w j).1) =
        (P.coeff (m + 1)) • (∑ j : ι, LinearMap.fst F V V (w j).1)
    rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [LinearMap.map_smul, LinearMap.map_smul, hw_rel j (w j), neg_smul, smul_neg, smul_smul,
      ← neg_smul, ← add_smul]
    congr 1
    have hc := congrArg (fun q : F[X] => q.coeff (m + 1)) (hL_mul j)
    rw [Polynomial.coeff_X_sub_C_mul] at hc
    rw [← hc]
    ring
  let Fsub : ℕ → Submodule F (∀ j : ι, K j) := fun r =>
    { carrier := { w : ∀ j : ι, K j | Ψ w = 0 ∧ ∀ m ≥ r, z (m + 1) w = 0 }
      add_mem' := fun {w₁ w₂} h₁ h₂ =>
        ⟨by rw [map_add, h₁.1, h₂.1, add_zero],
         fun m hm => by rw [map_add, h₁.2 m hm, h₂.2 m hm, add_zero]⟩
      zero_mem' := ⟨map_zero Ψ, fun m _ => map_zero (z (m + 1))⟩
      smul_mem' := fun c {w} hw =>
        ⟨by rw [LinearMap.map_smul, hw.1, smul_zero],
         fun m hm => by rw [LinearMap.map_smul, hw.2 m hm, smul_zero]⟩ }
  have hF0 : Fsub 0 = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hΨ0 : Ψ w = 0 := hw.1
    have hz0_aux : (z 0 w).2 = 0 := by
      have := hz_zero w
      rw [hΨ0, smul_zero] at this
      exact this
    have hz0_fst : (z 0 w).1 = 0 := by
      have h1 := hz_step 0 w
      have hz1 : z 1 w = 0 := hw.2 0 (Nat.zero_le 0)
      rw [hz1, map_zero, zero_add, hΨ0, smul_zero] at h1
      exact h1
    have hz0 : z 0 w = 0 := Prod.ext hz0_fst hz0_aux
    have hz_all : ∀ t : ℕ, z t w = 0 := by
      intro t
      cases t with
      | zero => exact hz0
      | succ m => exact hw.2 m (Nat.zero_le m)
    funext r
    apply Subtype.ext
    have heval : ∑ t ∈ Finset.range (Fintype.card ι), ((β r) ^ t) • z t w = 0 := by
      simp [hz_all]
    have hswap :
        (∑ t ∈ Finset.range (Fintype.card ι), ((β r) ^ t) • z t w) =
          ∑ j : ι, ((L j).eval (β r)) • (w j).1 := by
      calc
        ∑ t ∈ Finset.range (Fintype.card ι), ((β r) ^ t) • z t w
            = ∑ t ∈ Finset.range (Fintype.card ι),
                ∑ j : ι, (((β r) ^ t) * (L j).coeff t) • (w j).1 := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              change ((β r) ^ t) • (∑ j : ι, ((L j).coeff t) • (w j).1) = _
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl (fun j _ => by rw [smul_smul])
        _ = ∑ j : ι, (∑ t ∈ Finset.range (Fintype.card ι),
                (L j).coeff t * (β r) ^ t) • (w j).1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl (fun t _ => by rw [mul_comm])
        _ = ∑ j : ι, ((L j).eval (β r)) • (w j).1 := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hlt : (L j).natDegree < Fintype.card ι := by
                rw [hL_deg j]
                omega
              congr 1
              symm
              exact Polynomial.eval_eq_sum_range' hlt (β r)
    rw [hswap] at heval
    rw [Finset.sum_eq_single r
      (fun j _ hjr => by rw [hL_eval_eq_zero hjr.symm, zero_smul])
      (fun hr_abs => (hr_abs (Finset.mem_univ r)).elim)] at heval
    exact (smul_eq_zero.mp heval).resolve_left (hL_eval_ne r)
  have hF_ind : ∀ r : ℕ, Module.finrank F (Fsub r) ≤ r * Module.finrank F K₀ := by
    intro r
    induction r with
    | zero =>
      rw [hF0, finrank_bot, Nat.zero_mul]
    | succ r ih =>
      have hle : Fsub r ≤ Fsub (r + 1) :=
        fun w hw => ⟨hw.1, fun m hm => hw.2 m (by omega)⟩
      have hmemK₀ : ∀ v : Fsub (r + 1), z (r + 1) v.1 ∈ K₀ := by
        intro v
        have hstep := hz_step (r + 1) v.1
        have hz2 : z (r + 2) v.1 = 0 := v.2.2 (r + 1) (le_refl _)
        have hΨ0 : Ψ v.1 = 0 := v.2.1
        rw [hz2, map_zero, zero_add, hΨ0, smul_zero] at hstep
        exact ⟨⟨z (r + 1) v.1, hz_memW (r + 1) v.1⟩, hstep, rfl⟩
      let φ : Fsub (r + 1) →ₗ[F] (V × V) :=
        { toFun := fun v => z (r + 1) v.1
          map_add' := fun v₁ v₂ => map_add (z (r + 1)) v₁.1 v₂.1
          map_smul' := fun c v => LinearMap.map_smul (z (r + 1)) c v.1 }
      have hker_map : (LinearMap.ker φ).map (Fsub (r + 1)).subtype = Fsub r := by
        ext w
        simp only [Submodule.mem_map, LinearMap.mem_ker]
        constructor
        · rintro ⟨v, hv0, rfl⟩
          refine ⟨v.2.1, fun m hm => ?_⟩
          rcases eq_or_lt_of_le hm with rfl | hgt
          · exact hv0
          · exact v.2.2 m (by omega)
        · intro hw
          exact ⟨⟨w, hle hw⟩, hw.2 r (le_refl r), rfl⟩
      have hker_rank : Module.finrank F (LinearMap.ker φ) = Module.finrank F (Fsub r) := by
        rw [← hker_map, Submodule.finrank_map_subtype_eq]
      have hrn :=
        @LinearMap.finrank_range_add_finrank_ker F (Fsub (r + 1)) _ _ _ _ _ (V × V) _ _ _ φ
      have hrange_le : LinearMap.range φ ≤ K₀ := by
        rintro _ ⟨v, rfl⟩
        exact hmemK₀ v
      have hrange : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F K₀ :=
        Submodule.finrank_mono hrange_le
      rw [hker_rank] at hrn
      have : Module.finrank F (Fsub (r + 1)) ≤ Module.finrank F K₀ + r * Module.finrank F K₀ := by
        omega
      simpa [Nat.succ_mul, Nat.add_comm] using this
  have hF_ker : Fsub (Fintype.card ι - 1) = LinearMap.ker Ψ := by
    ext w
    simp only [Fsub, Submodule.mem_mk, LinearMap.mem_ker]
    refine ⟨fun hw => hw.1, fun hw => ⟨hw, fun m hm => ?_⟩⟩
    change ∑ j : ι, ((L j).coeff (m + 1)) • (w j).1 = 0
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hdeg_lt : (L j).natDegree < m + 1 := by
      rw [hL_deg j]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, zero_smul]
  have hKP_le : Module.finrank F (LinearMap.ker Ψ) ≤
      (Fintype.card ι - 1) * Module.finrank F K₀ := by
    have h1 := hF_ind (Fintype.card ι - 1)
    rwa [hF_ker] at h1
  have hDom_rn := @LinearMap.finrank_range_add_finrank_ker F (∀ j : ι, K j) _ _ _ _ _ V _ _ _ Ψ
  have hDom_eq : Module.finrank F (∀ j : ι, K j) = ∑ j : ι, Module.finrank F (K j) :=
    Module.finrank_pi_fintype F
  have hIm_sub : LinearMap.range Ψ ≤ LinearMap.range π₀ := by
    rintro _ ⟨w, rfl⟩
    refine Submodule.sum_mem _ (fun j _ => ?_)
    exact ⟨⟨(w j).1, (hu_mem j (w j)).1⟩, rfl⟩
  have hIm_le : Module.finrank F (LinearMap.range Ψ) ≤ Module.finrank F (LinearMap.range π₀) :=
    Submodule.finrank_mono hIm_sub
  omega

/-- Necessity of the rank-surcharge inequality over any finite-dimensional `F`-space `V`. -/
theorem linear_rank_surcharge_nec
    {k : ℕ} (hk : 3 ≤ k) (α : Fin k → F) (hα : Function.Injective α)
    (W : Submodule F (V × V)) (m : Fin k) :
    Module.finrank F W + (k - 3) * Module.finrank F (W.map (projMap (α m))) ≤
      ∑ j ∈ Finset.univ.erase m, Module.finrank F (W.map (projMap (α j))) := by
  let S := shearEquiv (V := V) (α m)
  let W' : Submodule F (V × V) := W.map S.toLinearMap
  have hW'_rank : Module.finrank F W' = Module.finrank F W :=
    LinearEquiv.finrank_map_eq S W
  have hmap_eq : ∀ j : Fin k,
      W'.map (projMap (V := V) (α j - α m)) = W.map (projMap (V := V) (α j)) := by
    intro j
    rw [← Submodule.map_comp, projMap_sub_comp_shear]
  let ι := { j : Fin k // j ≠ m }
  have hcard_ι : Fintype.card ι = k - 1 := by simp [ι]
  have hcard2 : 2 ≤ Fintype.card ι := by omega
  let β : ι → F := fun j => (α j.1 - α m)⁻¹
  have hμ_ne : ∀ j : ι, α j.1 - α m ≠ 0 := fun j => sub_ne_zero.mpr (hα.ne j.2)
  have hβ_ne : ∀ j : ι, β j ≠ 0 := fun j => inv_ne_zero (hμ_ne j)
  have hβ_inj : Function.Injective β := by
    intro j₁ j₂ h
    have h1 : α j₁.1 - α m = α j₂.1 - α m := inv_inj.mp h
    exact Subtype.ext (hα (sub_left_inj.mp h1))
  have hcore := nullity_sum_le_of_inv_slopes (V := V) hcard2 β hβ_inj hβ_ne W'
  let π₀ : W' →ₗ[F] V := (LinearMap.fst F V V).domRestrict W'
  let π_aux : W' →ₗ[F] V := (LinearMap.snd F V V).domRestrict W'
  change (∑ j : ι, Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux))) ≤
    Module.finrank F (LinearMap.range π₀) +
      (Fintype.card ι - 1) * Module.finrank F (LinearMap.ker π₀) at hcore
  have hrange0 : LinearMap.range π₀ = W'.map (projMap (V := V) 0) := by
    ext v
    simp [π₀, projMap]
  have h0_eq : W'.map (projMap (V := V) 0) = W.map (projMap (V := V) (α m)) := by
    simpa using hmap_eq m
  have hK₀_rn := LinearMap.finrank_range_add_finrank_ker π₀
  rw [hrange0, h0_eq, hW'_rank] at hK₀_rn
  have hKj_rn : ∀ j : ι,
      Module.finrank F (W.map (projMap (V := V) (α j.1))) +
        Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux)) = Module.finrank F W := by
    intro j
    have heq_map : π₀ + (β j)⁻¹ • π_aux = (projMap (V := V) (α j.1 - α m)).domRestrict W' := by
      ext u
      simp [π₀, π_aux, β, inv_inv]
    have hrn := LinearMap.finrank_range_add_finrank_ker ((projMap (V := V) (α j.1 - α m)).domRestrict W')
    have hrng : LinearMap.range ((projMap (V := V) (α j.1 - α m)).domRestrict W') =
        W'.map (projMap (V := V) (α j.1 - α m)) := LinearMap.range_domRestrict W' _
    rw [hrng, hmap_eq j.1, hW'_rank, ← heq_map] at hrn
    exact hrn
  rw [hrange0, h0_eq, hcard_ι] at hcore
  have hsum_d :
      (∑ j : ι, Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux))) =
        ∑ j ∈ Finset.univ.erase m,
          (Module.finrank F W - Module.finrank F (W.map (projMap (V := V) (α j)))) := by
    have hsub :
        (∑ j : ι, Module.finrank F (LinearMap.ker (π₀ + (β j)⁻¹ • π_aux))) =
          ∑ j : ι, (Module.finrank F W - Module.finrank F (W.map (projMap (V := V) (α j.1)))) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := hKj_rn j
      omega
    rw [hsub]
    symm
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have hsum_r_le :
      (∑ j ∈ Finset.univ.erase m, Module.finrank F (W.map (projMap (V := V) (α j)))) +
        (∑ j ∈ Finset.univ.erase m,
          (Module.finrank F W - Module.finrank F (W.map (projMap (V := V) (α j))))) =
        (k - 1) * Module.finrank F W := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.univ.erase m,
        Module.finrank F (W.map (projMap (V := V) (α j))) +
          (Module.finrank F W - Module.finrank F (W.map (projMap (V := V) (α j)))) =
          Module.finrank F W := by
      intro j _
      have hj_rn := LinearMap.finrank_range_add_finrank_ker ((projMap (V := V) (α j)).domRestrict W)
      rw [LinearMap.range_domRestrict] at hj_rn
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum_d] at hcore
  have hk_split : (k - 1) * Module.finrank F W =
      2 * Module.finrank F W + (k - 3) * Module.finrank F W := by
    have : k - 1 = 2 + (k - 3) := by omega
    rw [this, Nat.add_mul]
  have hk3_split :
      (k - 3) * Module.finrank F (W.map (projMap (V := V) (α m))) +
        (k - 3) * Module.finrank F (LinearMap.ker π₀) =
        (k - 3) * Module.finrank F W := by
    rw [← Nat.mul_add, hK₀_rn]
  have hcard_minus : k - 1 - 1 = k - 2 := by omega
  have hk2_split :
      (k - 2) * Module.finrank F (LinearMap.ker π₀) =
        Module.finrank F (LinearMap.ker π₀) + (k - 3) * Module.finrank F (LinearMap.ker π₀) := by
    have : k - 2 = 1 + (k - 3) := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  rw [hcard_minus, hk2_split] at hcore
  omega

end NecessityCore

section SufficiencyAndMainTheorem

variable {F : Type*} [Field F]

private def scalarProj (α : F) : (F × F) →ₗ[F] F :=
  LinearMap.fst F F F + α • LinearMap.snd F F F

private lemma scalarProj_apply (α : F) (p : F × F) : scalarProj α p = p.1 + α * p.2 := rfl

private lemma finrank_top_FF : Module.finrank F (⊤ : Submodule F (F × F)) = 2 := by
  rw [finrank_top, Module.finrank_prod, Module.finrank_self]

private lemma finrank_map_top_FF (α : F) :
    Module.finrank F ((⊤ : Submodule F (F × F)).map (scalarProj α)) = 1 := by
  have htop : (⊤ : Submodule F (F × F)).map (scalarProj α) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨(x, 0), trivial, by simp [scalarProj_apply]⟩
  rw [htop, finrank_top, Module.finrank_self]

private def kerLine (β : F) : Submodule F (F × F) :=
  F ∙ (-β, (1 : F))

private lemma finrank_kerLine (β : F) : Module.finrank F (kerLine β) = 1 := by
  apply finrank_span_singleton
  intro h
  have : (1 : F) = 0 := congrArg Prod.snd h
  exact one_ne_zero this

private lemma finrank_map_kerLine_self (β : F) :
    Module.finrank F ((kerLine β).map (scalarProj β)) = 0 := by
  have hz : scalarProj β (-β, (1 : F)) = 0 := by simp [scalarProj_apply]
  have hbot : (kerLine β).map (scalarProj β) = ⊥ := by
    rw [kerLine, Submodule.map_span, Set.image_singleton, hz, Submodule.span_singleton_eq_bot]
  rw [hbot, finrank_bot]

private lemma finrank_map_kerLine_ne {α β : F} (hne : α ≠ β) :
    Module.finrank F ((kerLine β).map (scalarProj α)) = 1 := by
  have htop : (kerLine β).map (scalarProj α) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hdiff : α - β ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨(y * (α - β)⁻¹) • (-β, (1 : F)), Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    simp only [LinearMap.map_smul, scalarProj_apply, smul_eq_mul, mul_one]
    have : -β + α = α - β := by ring
    rw [this, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
  rw [htop, finrank_top, Module.finrank_self]

private def freeLine : Submodule F (F × F) :=
  F ∙ ((1 : F), (0 : F))

private lemma finrank_freeLine : Module.finrank F (freeLine (F := F)) = 1 := by
  apply finrank_span_singleton
  intro h
  have : (1 : F) = 0 := congrArg Prod.fst h
  exact one_ne_zero this

private lemma finrank_map_freeLine (α : F) :
    Module.finrank F ((freeLine (F := F)).map (scalarProj α)) = 1 := by
  have htop : (freeLine (F := F)).map (scalarProj α) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨y • ((1 : F), (0 : F)), Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    simp [scalarProj_apply]
  rw [htop, finrank_top, Module.finrank_self]

private def assembleBlocksMap {n : ℕ} (B : Fin n → Submodule F (F × F)) :
    (∀ i : Fin n, B i) →ₗ[F] ((Fin n → F) × (Fin n → F)) where
  toFun u := (fun i => (u i).1.1, fun i => (u i).1.2)
  map_add' u v := by ext i <;> rfl
  map_smul' c u := by ext i <;> rfl

/-- Coordinatewise assembly of 1D blocks `B idx ≤ F × F` into `(Fin n → F) × (Fin n → F)`. -/
private def assembleBlocks {n : ℕ} (B : Fin n → Submodule F (F × F)) :
    Submodule F ((Fin n → F) × (Fin n → F)) :=
  LinearMap.range (assembleBlocksMap B)

private lemma finrank_assembleBlocks {n : ℕ} (B : Fin n → Submodule F (F × F)) :
    Module.finrank F (assembleBlocks B) = ∑ i : Fin n, Module.finrank F (B i) := by
  have hinj : Function.Injective (assembleBlocksMap B) := by
    intro u v huv
    funext i
    apply Subtype.ext
    apply Prod.ext
    · exact congrFun (congrArg Prod.fst huv) i
    · exact congrFun (congrArg Prod.snd huv) i
  unfold assembleBlocks
  have hrn := LinearMap.finrank_range_add_finrank_ker (assembleBlocksMap B)
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi_fintype F] at hrn
  exact hrn

private lemma finrank_map_assembleBlocks {n : ℕ} (B : Fin n → Submodule F (F × F)) (α : F) :
    Module.finrank F ((assembleBlocks B).map (projMap (V := Fin n → F) α)) =
      ∑ i : Fin n, Module.finrank F ((B i).map (scalarProj α)) := by
  let M := ∀ i : Fin n, (B i).map (scalarProj α)
  let jMap : M →ₗ[F] (Fin n → F) :=
    { toFun := fun w i => (w i).1
      map_add' := fun w₁ w₂ => by ext i; rfl
      map_smul' := fun c w => by ext i; rfl }
  have hinj : Function.Injective jMap := by
    intro w₁ w₂ hw
    funext i
    exact Subtype.ext (congrFun hw i)
  have hrange_eq : (assembleBlocks B).map (projMap (V := Fin n → F) α) = LinearMap.range jMap := by
    ext v
    simp only [assembleBlocks, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨p, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun i => ⟨(u i).1.1 + α * (u i).1.2, ⟨(u i).1, (u i).2, rfl⟩⟩, ?_⟩
      ext i
      rfl
    · rintro ⟨w, rfl⟩
      have hex : ∀ i : Fin n, ∃ q : B i, scalarProj α q.1 = (w i).1 := by
        intro i
        rcases (w i).2 with ⟨q, hq, hqeq⟩
        exact ⟨⟨q, hq⟩, hqeq⟩
      choose u hu using hex
      refine ⟨assembleBlocksMap B u, ⟨u, rfl⟩, ?_⟩
      ext i
      exact hu i
  rw [hrange_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker jMap
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_pi_fintype F] at hrn
  exact hrn

/-- Helper assigning `k` bucket multiplicities `g : Fin k → ℕ` across consecutive intervals. -/
private def findBucket : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ → Option (Fin k)
  | 0, _, _ => none
  | k + 1, g, x =>
      if x < g 0 then some 0
      else Option.map Fin.succ (findBucket (fun j : Fin k => g j.succ) (x - g 0))

private lemma findBucket_isSome_iff : ∀ {k : ℕ} (g : Fin k → ℕ) (x : ℕ),
    (findBucket g x).isSome ↔ x < ∑ j : Fin k, g j
  | 0, _, x => by simp [findBucket]
  | k + 1, g, x => by
      simp only [findBucket, Fin.sum_univ_succ]
      split_ifs with hx
      · simp only [Option.isSome_some, true_iff]
        omega
      · simp only [Option.isSome_map, findBucket_isSome_iff]
        omega

private lemma findBucket_succ_zero_iff {k : ℕ} (g : Fin (k + 1) → ℕ) (x : ℕ) :
    findBucket g x = some 0 ↔ x < g 0 := by
  simp only [findBucket]
  split_ifs with hx
  · simp [hx]
  · simp [hx]

private lemma findBucket_succ_succ_iff {k : ℕ} (g : Fin (k + 1) → ℕ) (x : ℕ) (j : Fin k) :
    findBucket g x = some j.succ ↔
      g 0 ≤ x ∧ findBucket (fun i : Fin k => g i.succ) (x - g 0) = some j := by
  simp only [findBucket]
  split_ifs with hx
  · constructor
    · intro h
      exact (Fin.succ_ne_zero j (Option.some.inj h).symm).elim
    · rintro ⟨hge, _⟩
      omega
  · simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, ha_eq⟩
      exact ⟨by omega, Fin.succ_inj.mp ha_eq ▸ ha⟩
    · rintro ⟨_, ha⟩
      exact ⟨j, ha, rfl⟩

private lemma card_filter_findBucket_eq : ∀ {k : ℕ} (g : Fin k → ℕ) (M : ℕ)
    (_hM : (∑ j : Fin k, g j) ≤ M) (j₀ : Fin k),
    ((Finset.range M).filter (fun x => findBucket g x = some j₀)).card = g j₀
  | 0, _, _, _, j₀ => Fin.elim0 j₀
  | k + 1, g, M, hM, j₀ => by
      rw [Fin.sum_univ_succ] at hM
      refine Fin.cases ?_ ?_ j₀
      · have hfilt : (Finset.range M).filter (fun x => findBucket g x = some 0) =
            Finset.range (g 0) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, findBucket_succ_zero_iff]
          omega
        rw [hfilt, Finset.card_range]
      · intro j'
        have ih := card_filter_findBucket_eq (fun j : Fin k => g j.succ) (M - g 0) (by omega) j'
        rw [← ih]
        refine Finset.card_bij (fun x _ => x - g 0) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range, findBucket_succ_succ_iff] at hx
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hx.2.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_filter, findBucket_succ_succ_iff] at hx₁ hx₂
          omega
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_range] at hy
          refine ⟨y + g 0, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range, findBucket_succ_succ_iff]
          exact ⟨by omega, by omega, by simpa using hy.2⟩

private def mkBlock {k : ℕ} (α : Fin k → F) (c : ℕ) (g : Fin k → ℕ) (f : ℕ) (x : ℕ) :
    Submodule F (F × F) :=
  if x < c then ⊤
  else if x < c + ∑ j : Fin k, g j then
    match findBucket g (x - c) with
    | some j => kerLine (α j)
    | none => ⊥
  else if x < c + (∑ j : Fin k, g j) + f then freeLine
  else ⊥

private lemma finrank_mkBlock {k : ℕ} (α : Fin k → F) (c : ℕ) (g : Fin k → ℕ) (f x : ℕ) :
    Module.finrank F (mkBlock α c g f x) =
      if x < c then 2
      else if x < c + ∑ j : Fin k, g j then 1
      else if x < c + (∑ j : Fin k, g j) + f then 1
      else 0 := by
  by_cases h1 : x < c
  · have hB : mkBlock α c g f x = ⊤ := by simp [mkBlock, h1]
    rw [hB, ite_eq_left h1]
    exact finrank_top_FF
  · rw [ite_eq_right h1]
    by_cases h2 : x < c + ∑ j : Fin k, g j
    · rw [ite_eq_left h2]
      have his : (findBucket g (x - c)).isSome :=
        (findBucket_isSome_iff g (x - c)).mpr (by omega)
      rcases Option.isSome_iff_exists.mp his with ⟨j, hj⟩
      have hB : mkBlock α c g f x = kerLine (α j) := by simp [mkBlock, h1, h2, hj]
      rw [hB]
      exact finrank_kerLine (α j)
    · rw [ite_eq_right h2]
      by_cases h3 : x < c + (∑ j : Fin k, g j) + f
      · have hB : mkBlock α c g f x = freeLine := by simp [mkBlock, h1, h2, h3]
        rw [hB, ite_eq_left h3]
        exact finrank_freeLine
      · have hB : mkBlock α c g f x = ⊥ := by simp [mkBlock, h1, h2, h3]
        rw [hB, ite_eq_right h3]
        exact finrank_bot F (F × F)

private lemma finrank_map_mkBlock {k : ℕ} (α : Fin k → F) (hα : Function.Injective α)
    (c : ℕ) (g : Fin k → ℕ) (f x : ℕ) (i : Fin k) :
    Module.finrank F ((mkBlock α c g f x).map (scalarProj (α i))) =
      if x < c then 1
      else if x < c + ∑ j : Fin k, g j then
        if findBucket g (x - c) = some i then 0 else 1
      else if x < c + (∑ j : Fin k, g j) + f then 1
      else 0 := by
  by_cases h1 : x < c
  · have hB : mkBlock α c g f x = ⊤ := by simp [mkBlock, h1]
    rw [hB, ite_eq_left h1]
    exact finrank_map_top_FF (α i)
  · rw [ite_eq_right h1]
    by_cases h2 : x < c + ∑ j : Fin k, g j
    · rw [ite_eq_left h2]
      have his : (findBucket g (x - c)).isSome :=
        (findBucket_isSome_iff g (x - c)).mpr (by omega)
      rcases Option.isSome_iff_exists.mp his with ⟨j, hj⟩
      have hB : mkBlock α c g f x = kerLine (α j) := by simp [mkBlock, h1, h2, hj]
      rw [hB, hj]
      by_cases hij : j = i
      · subst hij
        simp only [ite_true]
        exact finrank_map_kerLine_self (α j)
      · have hne : (some j : Option (Fin k)) ≠ some i := fun h => hij (Option.some.inj h)
        rw [ite_eq_right hne]
        exact finrank_map_kerLine_ne (hα.ne (Ne.symm hij))
    · rw [ite_eq_right h2]
      by_cases h3 : x < c + (∑ j : Fin k, g j) + f
      · have hB : mkBlock α c g f x = freeLine := by simp [mkBlock, h1, h2, h3]
        rw [hB, ite_eq_left h3]
        exact finrank_map_freeLine (α i)
      · have hB : mkBlock α c g f x = ⊥ := by simp [mkBlock, h1, h2, h3]
        rw [hB, ite_eq_right h3, Submodule.map_bot, finrank_bot]

/-- **C01 — Linear-Law Rank-Surcharge Theorem (`Necessity` + `Sufficiency`)**. -/
theorem linear_rank_surcharge_iff
    {k n : ℕ} (hk : 3 ≤ k) (α : Fin k → F) (hα : Function.Injective α)
    (h : ℕ) (r : Fin k → ℕ) :
    (∃ W : Submodule F ((Fin n → F) × (Fin n → F)),
      Module.finrank F W = h ∧
      ∀ j : Fin k, Module.finrank F (W.map (projMap (V := Fin n → F) (α j))) = r j) ↔
    ((∀ j : Fin k, r j ≤ min h n) ∧
     (∀ m : Fin k, h + (k - 3) * r m ≤ ∑ j ∈ Finset.univ.erase m, r j)) := by
  constructor
  · rintro ⟨W, hW, hr⟩
    refine ⟨?_, ?_⟩
    · intro j
      rw [← hr j, ← hW, le_min_iff]
      refine ⟨?_, ?_⟩
      · have hrn := LinearMap.finrank_range_add_finrank_ker
          ((projMap (V := Fin n → F) (α j)).domRestrict W)
        rw [LinearMap.range_domRestrict] at hrn
        omega
      · calc
          Module.finrank F (W.map (projMap (V := Fin n → F) (α j)))
              ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le _
          _ = n := by simp
    · intro m
      have hnec := linear_rank_surcharge_nec (V := Fin n → F) hk α hα W m
      simpa only [hW, hr] using hnec
  · rintro ⟨hr_bound, hr_surcharge⟩
    obtain ⟨m₀, _, hm₀_max⟩ :=
      Finset.exists_max_image Finset.univ r ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hrmax_le_h : r m₀ ≤ h := (hr_bound m₀).trans (min_le_left h n)
    have hrmax_le_n : r m₀ ≤ n := (hr_bound m₀).trans (min_le_right h n)
    let c : ℕ := h - r m₀
    let g : Fin k → ℕ := fun j => r m₀ - r j
    have hg_m0 : g m₀ = 0 := Nat.sub_self (r m₀)
    have hr_le_rmax : ∀ j : Fin k, r j ≤ r m₀ := fun j => hm₀_max j (Finset.mem_univ j)
    have hsum_g_erase : (∑ j ∈ Finset.univ.erase m₀, g j) = ∑ j : Fin k, g j := by
      have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ m₀)
      omega
    have hsum_r_erase :
        (∑ j ∈ Finset.univ.erase m₀, r j) + (∑ j ∈ Finset.univ.erase m₀, g j) =
          2 * r m₀ + (k - 3) * r m₀ := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j ∈ Finset.univ.erase m₀, r j + g j = r m₀ := fun j _ =>
        Nat.add_sub_of_le (hr_le_rmax j)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have : k - 1 = 2 + (k - 3) := by omega
      rw [this, Nat.add_mul]
    have hsurcharge0 := hr_surcharge m₀
    have hbudget : 2 * c + (∑ j : Fin k, g j) ≤ h := by
      have hc_def : c = h - r m₀ := rfl
      omega
    let f : ℕ := h - (2 * c + ∑ j : Fin k, g j)
    have hN_eq : c + (∑ j : Fin k, g j) + f = r m₀ := by
      have hc_def : c = h - r m₀ := rfl
      have hf_def : f = h - (2 * c + ∑ j : Fin k, g j) := rfl
      omega
    have hN_le_n : c + (∑ j : Fin k, g j) + f ≤ n := by omega
    let B : Fin n → Submodule F (F × F) := fun idx => mkBlock α c g f idx.1
    refine ⟨assembleBlocks B, ?_, ?_⟩
    · rw [finrank_assembleBlocks]
      have hcongr :
          (∑ idx : Fin n, Module.finrank F (B idx)) =
            ∑ idx : Fin n,
              (if idx.1 < c then 2
               else if idx.1 < c + ∑ j : Fin k, g j then 1
               else if idx.1 < c + (∑ j : Fin k, g j) + f then 1
               else 0) :=
        Finset.sum_congr rfl (fun idx _ => finrank_mkBlock α c g f idx.1)
      rw [hcongr, Fin.sum_univ_eq_sum_range
        (fun x => if x < c then 2
                  else if x < c + ∑ j : Fin k, g j then 1
                  else if x < c + (∑ j : Fin k, g j) + f then 1
                  else 0) n]
      have hsplit : ∀ M : ℕ, M ≤ n →
          (∑ x ∈ Finset.range M,
            (if x < c then 2
             else if x < c + ∑ j : Fin k, g j then 1
             else if x < c + (∑ j : Fin k, g j) + f then 1
             else 0)) =
            2 * min M c + (min M (c + ∑ j : Fin k, g j) - min M c) +
              (min M (c + (∑ j : Fin k, g j) + f) - min M (c + ∑ j : Fin k, g j)) := by
        intro M _
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          split_ifs <;> omega
      rw [hsplit n (le_refl n)]
      have hc_def : c = h - r m₀ := rfl
      have hf_def : f = h - (2 * c + ∑ j : Fin k, g j) := rfl
      omega
    · intro i
      rw [finrank_map_assembleBlocks]
      let fn : ℕ → ℕ := fun x =>
        if x < c then 1
        else if x < c + ∑ j : Fin k, g j then
          if findBucket g (x - c) = some i then 0 else 1
        else if x < c + (∑ j : Fin k, g j) + f then 1
        else 0
      have hcongr :
          (∑ idx : Fin n, Module.finrank F ((B idx).map (scalarProj (α i)))) =
            ∑ idx : Fin n, fn idx.1 :=
        Finset.sum_congr rfl (fun idx _ => finrank_map_mkBlock α hα c g f idx.1 i)
      rw [hcongr, Fin.sum_univ_eq_sum_range fn n]
      let ind_i : ℕ → ℕ := fun x =>
        if c ≤ x ∧ x < c + ∑ j : Fin k, g j ∧ findBucket g (x - c) = some i then 1 else 0
      have hpoint : ∀ x ∈ Finset.range n,
          fn x + ind_i x =
            if x < c + (∑ j : Fin k, g j) + f then 1 else 0 := by
        intro x _
        simp only [fn, ind_i]
        by_cases h1 : x < c
        · have hnotle : ¬ (c ≤ x ∧ x < c + ∑ j : Fin k, g j ∧ findBucket g (x - c) = some i) :=
            fun h => Nat.not_le_of_gt h1 h.1
          have hlt3 : x < c + (∑ j : Fin k, g j) + f := by
            have : c ≤ c + (∑ j : Fin k, g j) + f := Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
            exact lt_of_lt_of_le h1 this
          simp only [ite_eq_left h1, ite_eq_right hnotle, ite_eq_left hlt3]
        · have hle : c ≤ x := Nat.le_of_not_lt h1
          simp only [ite_eq_right h1]
          by_cases h2 : x < c + ∑ j : Fin k, g j
          · have hlt3 : x < c + (∑ j : Fin k, g j) + f :=
              lt_of_lt_of_le h2 (Nat.le_add_right _ _)
            simp only [ite_eq_left h2, ite_eq_left hlt3]
            by_cases hb : findBucket g (x - c) = some i
            · have hand : c ≤ x ∧ x < c + ∑ j : Fin k, g j ∧ findBucket g (x - c) = some i :=
                ⟨hle, h2, hb⟩
              simp only [ite_eq_left hb, ite_eq_left hand]
            · have hnand : ¬ (c ≤ x ∧ x < c + ∑ j : Fin k, g j ∧ findBucket g (x - c) = some i) :=
                fun h => hb h.2.2
              simp only [ite_eq_right hb, ite_eq_right hnand]
          · have hnand : ¬ (c ≤ x ∧ x < c + ∑ j : Fin k, g j ∧ findBucket g (x - c) = some i) :=
              fun h => h2 h.2.1
            simp only [ite_eq_right h2, ite_eq_right hnand, Nat.add_zero]
      have hsum_add :
          (∑ x ∈ Finset.range n, fn x) + (∑ x ∈ Finset.range n, ind_i x) =
            c + (∑ j : Fin k, g j) + f := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpoint]
        have : (Finset.range n).filter (fun x => x < c + (∑ j : Fin k, g j) + f) =
            Finset.range (c + (∑ j : Fin k, g j) + f) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [Finset.sum_boole, Nat.cast_id, this, Finset.card_range]
      have hsum_ind : (∑ x ∈ Finset.range n, ind_i x) = g i := by
        have hcard_eq :
            (∑ x ∈ Finset.range n, ind_i x) =
              ((Finset.range (∑ j : Fin k, g j)).filter (fun y => findBucket g y = some i)).card := by
          simp only [ind_i, Finset.sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun x _ => x - c) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
            exact ⟨by omega, hx.2.2.2⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_filter] at hx₁ hx₂
            omega
          · intro y hy
            rw [Finset.mem_filter, Finset.mem_range] at hy
            refine ⟨y + c, ?_, by omega⟩
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega, by omega, by simpa using hy.2⟩
        rw [hcard_eq]
        exact card_filter_findBucket_eq g (∑ j : Fin k, g j) (le_refl _) i
      have hgi_def : g i = r m₀ - r i := rfl
      have hri_le : r i ≤ r m₀ := hr_le_rmax i
      omega

/-- Sharp counterexample to projective sufficiency at `k = q + 1`, `h = n = 1` over a finite field. -/
theorem projective_all_ones_impossible_at_card_add_one
    [Fintype F] (W : Submodule F (F × F)) (hW : Module.finrank F W = 1) :
    ∃ s : Option F,
      Module.finrank F
        (W.map (projForm (V := F)
          (match s with | some α => ((1 : F), α) | none => ((0 : F), (1 : F))))) = 0 := by
  have hbot : W ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hW
    exact Nat.one_ne_zero hW.symm
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hspan : F ∙ v = W := eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
    (by rw [finrank_span_singleton hv0, hW])
  by_cases hv2 : v.2 = 0
  · refine ⟨none, ?_⟩
    have hv_zero : projForm (V := F) ((0 : F), (1 : F)) v = 0 := by simp [projForm, hv2]
    have hmap_bot : W.map (projForm (V := F) ((0 : F), (1 : F))) = ⊥ := by
      rw [← hspan, Submodule.map_span, Set.image_singleton, hv_zero, Submodule.span_singleton_eq_bot]
    rw [hmap_bot, finrank_bot]
  · refine ⟨some (-v.1 * (v.2)⁻¹), ?_⟩
    have hv_zero : projForm (V := F) ((1 : F), -v.1 * (v.2)⁻¹) v = 0 := by
      simp [projForm, mul_assoc, inv_mul_cancel₀ hv2]
    have hmap_bot : W.map (projForm (V := F) ((1 : F), -v.1 * (v.2)⁻¹)) = ⊥ := by
      rw [← hspan, Submodule.map_span, Set.image_singleton, hv_zero, Submodule.span_singleton_eq_bot]
    rw [hmap_bot, finrank_bot]

end SufficiencyAndMainTheorem

end

end FourAP
