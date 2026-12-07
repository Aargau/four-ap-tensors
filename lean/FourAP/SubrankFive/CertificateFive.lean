import FourAP.PrimeSumDiffDichotomy
import FourAP.SubrankFive.PhiFive
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# Target `2(b)` — Rational Certificate, Optimal-Law Existence, and AVZ Discharge at `p = 5`

Formalizes:
1. `entBits`, `alphaFive`, `InAVZRel`, `avzDiffRank`, `InAVZCoupling`, and `pWitFiveRat` matching
   the approved Rev. 2 specification.
2. `pWitFive_uniform_and_collision`: exact rational verification of the `(94, 61, 30, 14, 0)`
   witness (`c = 199 / 15600`, uniform marginals `1 / 5`, `5 * 9 * c < 1`,
   `5 * 281 ^ 2 * c ^ 3 < 1`) using pure kernel `decide` and `norm_num` (zero `native_decide`).
3. `exists_optimal_law_discharging_avz_five`: existence of a maximum-entropy uniform-marginal law
   `P*` on `Φ₅` satisfying `log₂ 5 ≤ entBits P* id`, the `(R, Q)` non-vacuity guard, and the AVZ
   collision inequality across all rank-`2` and rank-`1` relations at threshold `log₂ 5`.
-/

namespace FourAP

open scoped BigOperators

/-- Base-2 Shannon entropy (in bits), matching AVZ Theorem 3 (*Electron. J. Combin.* 27(3), 2020, P3.12). -/
noncomputable def entBits {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  ent p X / Real.log 2

/-- Injective integer labels `α₀ = α₁ = α₂ = id`, `α₃(x) = x - 8` summing to `0` on `Φ₅`. -/
def alphaFive (j : Fin 4) (x : Fin 5) : ℤ :=
  if j = 3 then (x.1 : ℤ) - 8 else (x.1 : ℤ)

lemma alphaFive_injective (j : Fin 4) : Function.Injective (alphaFive j) := by
  intro a b hab
  unfold alphaFive at hab
  by_cases hj : j = 3 <;> simp [hj] at hab
  · exact Fin.ext (by omega)
  · exact Fin.ext hab

lemma alphaFive_sum_eq_zero {a : Fin 4 → Fin 5} (ha : a ∈ phiFive) :
    (∑ j : Fin 4, alphaFive j (a j)) = 0 := by
  have hdeg : (∑ j : Fin 4, (a j).1) = 8 := ((phiFive_eq_nonzero_moment_deg_eight a).mp ha).1
  rw [sum_deg_eq_tuple4] at hdeg
  rw [Fin.sum_univ_four]
  have h0 : alphaFive 0 (a 0) = ((a 0).1 : ℤ) := rfl
  have h1 : alphaFive 1 (a 1) = ((a 1).1 : ℤ) := rfl
  have h2 : alphaFive 2 (a 2) = ((a 2).1 : ℤ) := rfl
  have h3 : alphaFive 3 (a 3) = ((a 3).1 : ℤ) - 8 := rfl
  rw [h0, h1, h2, h3]
  omega

lemma alphaFive_sub (j : Fin 4) (a b : Fin 5) :
    alphaFive j a - alphaFive j b = (a.1 : ℤ) - (b.1 : ℤ) := by
  unfold alphaFive
  by_cases hj : j = 3 <;> simp [hj]

/-- AVZ collision-relation family `mathscr{R}(Φ)`: subsets of `Φ × Φ` not contained in the diagonal
    and agreeing on at least one coordinate (`V : Fin k → Type` in universe `0`). -/
def InAVZRel {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (R : Finset ((∀ j, V j) × (∀ j, V j))) : Prop :=
  (R : Set ((∀ j, V j) × (∀ j, V j))) ⊆ (Φ ×ˢ Φ : Set ((∀ j, V j) × (∀ j, V j))) ∧
  (∃ xy ∈ R, xy.1 ≠ xy.2) ∧
  (∃ i : Fin k, ∀ xy ∈ R, xy.1 i = xy.2 i)

/-- Rational rank `r_α(R)` over `ℚ` of `{α(x) - α(y) : (x, y) ∈ R} ⊆ ℚ^k`. -/
noncomputable def avzDiffRank {k : ℕ} {V : Fin k → Type}
    (α : ∀ j : Fin k, V j → ℤ) (R : Finset ((∀ j, V j) × (∀ j, V j))) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ
    {v : Fin k → ℚ | ∃ xy ∈ R, ∀ j, v j = ((α j (xy.1 j) - α j (xy.2 j) : ℤ) : ℚ)})

/-- AVZ coupling set `mathscr{Q}_{R, (P₁,...,P_k)}`: probability distributions on `R` whose `2k`
    single-coordinate marginals equal `P₁,...,P_k, P₁,...,P_k`. -/
def InAVZCoupling {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (P : Φ → ℝ)
    (R : Finset ((∀ j, V j) × (∀ j, V j))) (Q : R → ℝ) : Prop :=
  IsProb Q ∧
  (∀ j : Fin k, ∀ v : V j,
    massOf Q (fun xy => xy.1.1 j) v = massOf P (fun x => x.1 j) v ∧
    massOf Q (fun xy => xy.1.2 j) v = massOf P (fun x => x.1 j) v)

/-- Exact rational witness from integer potential `(94, 61, 30, 14, 0)` on `Φ₅`. -/
def pWitFiveRat (x : phiFive) : ℚ :=
  (∑ j : Fin 4, (![94, 61, 30, 14, 0] : Fin 5 → ℚ) (x.1 j)) / (5 * 2496)

/-! ## Section 1: Kernel-Checked Verification of the Exact Rational Witness -/

section WitnessCheck

private def uFiveNat (d : Fin 5) : ℕ :=
  match d with
  | ⟨0, _⟩ => 94
  | ⟨1, _⟩ => 61
  | ⟨2, _⟩ => 30
  | ⟨3, _⟩ => 14
  | ⟨4, _⟩ => 0

private lemma vec_uFive_eq (d : Fin 5) :
    (![94, 61, 30, 14, 0] : Fin 5 → ℚ) d = (uFiveNat d : ℚ) := by
  fin_cases d <;> rfl

private def wFiveNat4 (q : Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℕ :=
  uFiveNat q.1 + uFiveNat q.2.1 + uFiveNat q.2.2.1 + uFiveNat q.2.2.2

private lemma pWitFiveRat_eq (x : phiFive) :
    pWitFiveRat x = (wFiveNat4 (tuple4Equiv.symm x.1) : ℚ) / 12480 := by
  unfold pWitFiveRat wFiveNat4
  rw [Fin.sum_univ_four]
  have hsymm : tuple4Equiv.symm x.1 = (x.1 0, x.1 1, x.1 2, x.1 3) := rfl
  rw [hsymm]
  simp only [vec_uFive_eq]
  push_cast
  ring

private lemma sum_wFiveNat4 : (phiFiveFastList.map wFiveNat4).sum = 12480 := by
  decide

private lemma sum_wFiveNat4_sq :
    (phiFiveFastList.map (fun q => wFiveNat4 q ^ 2)).sum = 1986816 := by
  decide

private lemma marg_wFiveNat4_all :
    ((List.finRange 4).all fun j =>
     (List.finRange 5).all fun v =>
       decide ((phiFiveFastList.map (fun q =>
         if tuple4Get j q = v then wFiveNat4 q else 0)).sum = 2496)) = true := by
  decide

private lemma tuple4Get_symm (j : Fin 4) (i : Fin 4 → Fin 5) :
    tuple4Get j (tuple4Equiv.symm i) = i j := by
  fin_cases j <;> rfl

theorem pWitFive_uniform_and_collision :
    IsProb (fun x : phiFive => (pWitFiveRat x : ℝ)) ∧
    (∀ j : Fin 4, ∀ v : Fin 5,
      massOf (fun x : phiFive => (pWitFiveRat x : ℝ)) (fun x => x.1 j) v = 1 / 5) ∧
    (∑ x : phiFive, (pWitFiveRat x) ^ 2 = (199 : ℚ) / 15600) ∧
    (5 : ℚ) * 9 * (199 / 15600) < 1 ∧
    (5 : ℚ) * 281 ^ 2 * ((199 : ℚ) / 15600) ^ 3 < 1 := by
  have hnonneg : ∀ x : phiFive, 0 ≤ (pWitFiveRat x : ℝ) := by
    intro x
    rw [pWitFiveRat_eq]
    positivity
  have hsum_rat : (∑ x : phiFive, pWitFiveRat x) = 1 := by
    simp_rw [pWitFiveRat_eq, div_eq_mul_inv, ← Finset.sum_mul]
    have hnat : (∑ x : phiFive, (wFiveNat4 (tuple4Equiv.symm x.1) : ℚ)) =
        ((∑ x : phiFive, wFiveNat4 (tuple4Equiv.symm x.1) : ℕ) : ℚ) := by push_cast; rfl
    rw [hnat, sum_phiFive_nat, sum_wFiveNat4]
    norm_num
  have hsum_real : (∑ x : phiFive, (pWitFiveRat x : ℝ)) = 1 := by
    exact_mod_cast hsum_rat
  have hmarg : ∀ j : Fin 4, ∀ v : Fin 5,
      massOf (fun x : phiFive => (pWitFiveRat x : ℝ)) (fun x => x.1 j) v = 1 / 5 := by
    intro j v
    unfold massOf
    rw [Finset.sum_filter]
    simp_rw [pWitFiveRat_eq]
    have hite : ∀ x : phiFive,
        (if x.1 j = v then (((wFiveNat4 (tuple4Equiv.symm x.1) : ℚ) / 12480 : ℚ) : ℝ) else 0) =
          (((if tuple4Get j (tuple4Equiv.symm x.1) = v then
              wFiveNat4 (tuple4Equiv.symm x.1) else 0 : ℕ) : ℝ) / 12480) := by
      intro x
      rw [tuple4Get_symm]
      split_ifs <;> push_cast <;> ring
    simp_rw [hite, div_eq_mul_inv, ← Finset.sum_mul]
    have hnat : (∑ x : phiFive,
        ((if tuple4Get j (tuple4Equiv.symm x.1) = v then
            wFiveNat4 (tuple4Equiv.symm x.1) else 0 : ℕ) : ℝ)) =
        ((∑ x : phiFive,
          (if tuple4Get j (tuple4Equiv.symm x.1) = v then
            wFiveNat4 (tuple4Equiv.symm x.1) else 0) : ℕ) : ℝ) := by push_cast; rfl
    rw [hnat, sum_phiFive_nat (fun q => if tuple4Get j q = v then wFiveNat4 q else 0)]
    have hj := (List.all_eq_true.mp marg_wFiveNat4_all) j (List.mem_finRange j)
    have hv := (List.all_eq_true.mp hj) v (List.mem_finRange v)
    rw [decide_eq_true_eq] at hv
    rw [hv]
    norm_num
  have hsq : (∑ x : phiFive, (pWitFiveRat x) ^ 2) = (199 : ℚ) / 15600 := by
    have hrew : ∀ x : phiFive,
        (pWitFiveRat x) ^ 2 = ((wFiveNat4 (tuple4Equiv.symm x.1) ^ 2 : ℕ) : ℚ) / (12480 ^ 2) := by
      intro x
      rw [pWitFiveRat_eq, div_pow]
      push_cast
      rfl
    simp_rw [hrew, div_eq_mul_inv, ← Finset.sum_mul]
    have hnat : (∑ x : phiFive, ((wFiveNat4 (tuple4Equiv.symm x.1) ^ 2 : ℕ) : ℚ)) =
        ((∑ x : phiFive, wFiveNat4 (tuple4Equiv.symm x.1) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
    rw [hnat, sum_phiFive_nat (fun q => wFiveNat4 q ^ 2), sum_wFiveNat4_sq]
    norm_num
  exact ⟨⟨hnonneg, hsum_real⟩, hmarg, hsq, by norm_num, by norm_num⟩

end WitnessCheck

/-! ## Section 2: Elementary Entropy Bounds (Rényi Collision, Cardinality, Fiber, Uniform) -/

section EntropyBounds

/-- Collision-entropy lower bound: `-log (∑ x, p(x)²) ≤ ent p id`. -/
private lemma neg_log_sum_sq_le_ent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : Ω → ℝ} (hp : IsProb p) :
    -Real.log (∑ x : Ω, (p x) ^ 2) ≤ ent p id := by
  let c : ℝ := ∑ x : Ω, (p x) ^ 2
  have hc_pos : 0 < c := by
    by_contra hnp
    have hle : c ≤ 0 := not_lt.mp hnp
    have hsum0 : ∑ x : Ω, (p x) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun x _ => sq_nonneg (p x))
    have hall0 : ∀ x : Ω, p x = 0 := by
      intro x
      have hx2 : (p x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (p y))).mp hsum0 x (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hx2
    have h1 := hp.sum_eq_one
    simp [hall0] at h1
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  rw [ent_id_eq_sum]
  have hsplit : -Real.log c = ∑ x : Ω, p x * (-Real.log c) := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hterm : ∀ x : Ω, p x * (-Real.log c) - Real.negMulLog (p x) ≤ p x * (p x / c - 1) := by
    intro x
    rcases eq_or_lt_of_le (hp.nonneg x) with hx0 | hx_pos
    · simp [← hx0]
    · have hlog : Real.log ((p x) / c) ≤ p x / c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hx_pos hc_pos)
      have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hx_pos)
      have heq : p x * (-Real.log c) - Real.negMulLog (p x) = p x * Real.log ((p x) / c) := by
        simp only [Real.negMulLog]
        rw [Real.log_div (ne_of_gt hx_pos) hc_ne]
        ring
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hterm x)
  have hrhs : (∑ x : Ω, p x * (p x / c - 1)) = 0 := by
    have hrew : ∀ x : Ω, p x * (p x / c - 1) = (p x) ^ 2 * c⁻¹ - p x := by
      intro x; ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one]
    change c * c⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ hc_ne, sub_self]
  rw [Finset.sum_sub_distrib, ← hsplit, hrhs] at hsum
  linarith

/-- Cardinality upper bound: `ent Q id ≤ log |R|` for any probability law `Q` on a `Finset` `R`. -/
private lemma ent_id_le_log_card {α : Type*} [DecidableEq α]
    (R : Finset α) {Q : R → ℝ} (hQ : IsProb Q) :
    ent Q id ≤ Real.log (R.card : ℝ) := by
  have hR_pos : 0 < R.card := by
    by_contra h0
    have hemp : R.card = 0 := by omega
    have hEmpty : IsEmpty R := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]
      exact hemp
    have h1 := hQ.sum_eq_one
    simp [Finset.univ_eq_empty] at h1
  have hN_pos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr hR_pos
  have hN_ne : (R.card : ℝ) ≠ 0 := ne_of_gt hN_pos
  rw [ent_id_eq_sum]
  have hsplit : Real.log (R.card : ℝ) = ∑ xy : R, Q xy * Real.log (R.card : ℝ) := by
    rw [← Finset.sum_mul, hQ.sum_eq_one, one_mul]
  have hterm : ∀ xy : R,
      Real.negMulLog (Q xy) - Q xy * Real.log (R.card : ℝ) ≤ (1 : ℝ) / (R.card : ℝ) - Q xy := by
    intro xy
    rcases eq_or_lt_of_le (hQ.nonneg xy) with h0 | hpos
    · simp only [← h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hN_pos) hpos)
      have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have heq : Real.negMulLog (Q xy) - Q xy * Real.log (R.card : ℝ) =
          Q xy * Real.log (((1 : ℝ) / (R.card : ℝ)) / Q xy) := by
        simp only [Real.negMulLog]
        rw [Real.log_div (ne_of_gt (div_pos one_pos hN_pos)) (ne_of_gt hpos),
            one_div, Real.log_inv]
        ring
      have hrhs : Q xy * (((1 : ℝ) / (R.card : ℝ)) / Q xy - 1) =
          (1 : ℝ) / (R.card : ℝ) - Q xy := by
        have hne : Q xy ≠ 0 := ne_of_gt hpos
        field_simp [hne]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun xy _ => hterm xy)
  have hrhs : (∑ xy : R, ((1 : ℝ) / (R.card : ℝ) - Q xy)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        hQ.sum_eq_one, nsmul_eq_mul]
    field_simp [hN_ne]
    ring
  rw [Finset.sum_sub_distrib, ← hsplit, hrhs] at hsum
  linarith

/-- Conditional fiber bound: if every fiber `{xy : R | π(xy) = x}` has size at most `3`, then
    `ent Q id ≤ ent Q π + log 3`. -/
private lemma ent_id_le_ent_add_log_three {Ω α : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α]
    {Q : Ω → ℝ} (hQ : IsProb Q) (π : Ω → α)
    (hfib : ∀ x : α, (Finset.univ.filter (fun ω : Ω => π ω = x)).card ≤ 3) :
    ent Q id ≤ ent Q π + Real.log 3 := by
  rw [ent_id_eq_sum, ent_eq_sum_univ]
  have hpart : (∑ ω : Ω, Real.negMulLog (Q ω)) =
      ∑ x : α, ∑ ω ∈ Finset.univ.filter (fun ω : Ω => π ω = x), Real.negMulLog (Q ω) := by
    have hmaps : ((Finset.univ : Finset Ω) : Set Ω).MapsTo π (Finset.univ : Finset α) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    exact (Finset.sum_fiberwise_of_maps_to hmaps (fun ω => Real.negMulLog (Q ω))).symm
  have hmass_sum : (∑ x : α, massOf Q π x) = 1 := by
    rw [sum_massOf_superset Q π (Finset.subset_univ _), hQ.sum_eq_one]
  have hlog3 : Real.log 3 = ∑ x : α, massOf Q π x * Real.log 3 := by
    rw [← Finset.sum_mul, hmass_sum, one_mul]
  rw [hpart, hlog3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  let S : Finset Ω := Finset.univ.filter (fun ω : Ω => π ω = x)
  let M : ℝ := massOf Q π x
  have hM_def : M = ∑ ω ∈ S, Q ω := rfl
  have hM_nonneg : 0 ≤ M := massOf_nonneg hQ.nonneg π x
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hall0 : ∀ ω ∈ S, Q ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hQ.nonneg ω)).mp (hM_def.symm.trans hM0.symm)
    change (∑ ω ∈ S, Real.negMulLog (Q ω)) ≤ Real.negMulLog M + M * Real.log 3
    rw [← hM0, Real.negMulLog_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_zero (fun ω hω => by rw [hall0 ω hω, Real.negMulLog_zero])]
  · have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hsplitM : Real.negMulLog M + M * Real.log 3 =
        ∑ ω ∈ S, Q ω * (-Real.log M + Real.log 3) := by
      rw [← Finset.sum_mul, ← hM_def]
      simp only [Real.negMulLog]
      ring
    have hterm : ∀ ω ∈ S,
        Real.negMulLog (Q ω) - Q ω * (-Real.log M + Real.log 3) ≤ M / 3 - Q ω := by
      intro ω _
      rcases eq_or_lt_of_le (hQ.nonneg ω) with h0 | hpos
      · simp only [← h0, Real.negMulLog_zero, zero_mul, sub_zero]
        positivity
      · have h3_pos : (0 : ℝ) < 3 := by norm_num
        have h3_ne : (3 : ℝ) ≠ 0 := by norm_num
        have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hM_pos h3_pos) hpos)
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have heq : Real.negMulLog (Q ω) - Q ω * (-Real.log M + Real.log 3) =
            Q ω * Real.log ((M / 3) / Q ω) := by
          simp only [Real.negMulLog]
          rw [Real.log_div (ne_of_gt (div_pos hM_pos h3_pos)) (ne_of_gt hpos),
              Real.log_div hM_ne h3_ne]
          ring
        have hrhs : Q ω * ((M / 3) / Q ω - 1) = M / 3 - Q ω := by
          have hne : Q ω ≠ 0 := ne_of_gt hpos
          field_simp [hne]
        linarith
    have hsum := Finset.sum_le_sum hterm
    have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast hfib x
    have hrhs : (∑ ω ∈ S, (M / 3 - Q ω)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← hM_def, nsmul_eq_mul]
      nlinarith
    change (∑ ω ∈ S, Real.negMulLog (Q ω)) ≤ Real.negMulLog M + M * Real.log 3
    rw [hsplitM]
    rw [Finset.sum_sub_distrib] at hsum
    linarith

/-- Uniform marginal entropy on `Fin 5` equals `log 5`. -/
private lemma ent_uniform_fin5 {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (X : Ω → Fin 5) (hunif : ∀ v : Fin 5, massOf p X v = 1 / 5) :
    ent p X = Real.log 5 := by
  rw [ent_eq_sum_univ]
  simp_rw [hunif]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [Real.negMulLog, nsmul_eq_mul]
  rw [one_div, Real.log_inv]
  ring

end EntropyBounds

/-! ## Section 3: Compactness Existence of `P*` & Rank Classification `r(R) ∈ {1, 2}` -/

section OptimalLawAndRank

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert a s ha ih =>
    have hcongr : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def UnifMargSetFive : Set (phiFive → ℝ) :=
  {P | (∀ x : phiFive, 0 ≤ P x) ∧ (∑ x : phiFive, P x = 1) ∧
       ∀ j : Fin 4, ∀ v : Fin 5, massOf P (fun x => x.1 j) v = 1 / 5}

private lemma exists_max_ent_unifMargFive :
    ∃ pStar ∈ UnifMargSetFive,
      (∀ P ∈ UnifMargSetFive, ent P id ≤ ent pStar id) ∧
      -Real.log ((199 : ℝ) / 15600) ≤ ent pStar id := by
  have hwit := pWitFive_uniform_and_collision
  let pWit : phiFive → ℝ := fun x => (pWitFiveRat x : ℝ)
  have hpWit_mem : pWit ∈ UnifMargSetFive := ⟨hwit.1.nonneg, hwit.1.sum_eq_one, hwit.2.1⟩
  have hsub : UnifMargSetFive ⊆ Set.pi Set.univ (fun _ : phiFive => Set.Icc (0 : ℝ) 1) := by
    intro P hP x _
    refine ⟨hP.1 x, ?_⟩
    have hprob : IsProb P := ⟨hP.1, hP.2.1⟩
    have hm := massOf_le_one hprob id x
    rwa [massOf_id] at hm
  have hclosed_nonneg : IsClosed {P : phiFive → ℝ | ∀ x : phiFive, 0 ≤ P x} := by
    have heq : {P : phiFive → ℝ | ∀ x : phiFive, 0 ≤ P x} =
        ⋂ x : phiFive, (fun P : phiFive → ℝ => P x) ⁻¹' Set.Ici 0 := by ext P; simp
    rw [heq]
    exact isClosed_iInter fun x => isClosed_Ici.preimage (continuous_apply x)
  have hclosed_sum : IsClosed {P : phiFive → ℝ | ∑ x : phiFive, P x = 1} :=
    isClosed_eq
      (continuous_sum_real Finset.univ (fun (x : phiFive) (P : phiFive → ℝ) => P x)
        fun x _ => continuous_apply x)
      continuous_const
  have hclosed_marg : IsClosed
      {P : phiFive → ℝ | ∀ j : Fin 4, ∀ v : Fin 5, massOf P (fun x => x.1 j) v = 1 / 5} := by
    have heq : {P : phiFive → ℝ | ∀ j : Fin 4, ∀ v : Fin 5, massOf P (fun x => x.1 j) v = 1 / 5} =
        ⋂ (j : Fin 4) (v : Fin 5),
          {P : phiFive → ℝ | massOf P (fun x => x.1 j) v = 1 / 5} := by ext P; simp
    rw [heq]
    refine isClosed_iInter fun j => isClosed_iInter fun v => ?_
    unfold massOf
    exact isClosed_eq
      (continuous_sum_real (Finset.univ.filter (fun x : phiFive => x.1 j = v))
        (fun (x : phiFive) (P : phiFive → ℝ) => P x) fun x _ => continuous_apply x)
      continuous_const
  have hclosed : IsClosed UnifMargSetFive := by
    have hunif_eq : UnifMargSetFive =
        ({P : phiFive → ℝ | ∀ x : phiFive, 0 ≤ P x} ∩ {P : phiFive → ℝ | ∑ x : phiFive, P x = 1}) ∩
        {P : phiFive → ℝ | ∀ j : Fin 4, ∀ v : Fin 5, massOf P (fun x => x.1 j) v = 1 / 5} := by
      ext P
      simp [UnifMargSetFive, Set.mem_inter_iff, and_assoc]
    rw [hunif_eq]
    exact (hclosed_nonneg.inter hclosed_sum).inter hclosed_marg
  have hcomp : IsCompact UnifMargSetFive :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun P : phiFive → ℝ => ent P id) := by
    have heq : (fun P : phiFive → ℝ => ent P id) =
        fun P => ∑ x : phiFive, Real.negMulLog (P x) := by
      ext P; exact ent_id_eq_sum P
    rw [heq]
    exact continuous_sum_real Finset.univ
      (fun (x : phiFive) (P : phiFive → ℝ) => Real.negMulLog (P x))
      fun x _ => Real.continuous_negMulLog.comp (continuous_apply x)
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ :=
    hcomp.exists_isMaxOn ⟨pWit, hpWit_mem⟩ hcont.continuousOn
  refine ⟨pStar, hpStar_mem, fun P hP => hpStar_max hP, ?_⟩
  have hrenyi := neg_log_sum_sq_le_ent hwit.1
  have hsq_real : (∑ x : phiFive, (pWit x) ^ 2) = (199 : ℝ) / 15600 := by
    have hq : (((∑ x : phiFive, (pWitFiveRat x) ^ 2 : ℚ)) : ℝ) = (((199 : ℚ) / 15600 : ℚ) : ℝ) :=
      congrArg Rat.cast hwit.2.2.1
    push_cast at hq
    exact hq
  rw [hsq_real] at hrenyi
  exact hrenyi.trans (hpStar_max hpWit_mem)

private def diffVecQ (xy : (Fin 4 → Fin 5) × (Fin 4 → Fin 5)) : Fin 4 → ℚ :=
  fun j => ((alphaFive j (xy.1 j) - alphaFive j (xy.2 j) : ℤ) : ℚ)

private lemma diffVecQ_apply (xy : (Fin 4 → Fin 5) × (Fin 4 → Fin 5)) (j : Fin 4) :
    diffVecQ xy j = ((xy.1 j).1 : ℚ) - ((xy.2 j).1 : ℚ) := by
  unfold diffVecQ
  rw [alphaFive_sub]
  push_cast
  rfl

private lemma mem_phiFive_pair
    {R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))}
    (hR_sub : (R : Set ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))) ⊆
      (phiFive ×ˢ phiFive : Set ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))))
    {xy : (Fin 4 → Fin 5) × (Fin 4 → Fin 5)} (hxy : xy ∈ R) :
    xy.1 ∈ phiFive ∧ xy.2 ∈ phiFive :=
  Set.mem_prod.mp (hR_sub hxy)

private lemma avzDiffRank_mem_one_two
    {R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))} (hR : InAVZRel phiFive R) :
    avzDiffRank alphaFive R = 1 ∨ avzDiffRank alphaFive R = 2 := by
  rcases hR with ⟨hR_sub, ⟨xy₀, hxy₀_mem, hxy₀_ne⟩, ⟨i₀, hi₀⟩⟩
  let S_gen : Set (Fin 4 → ℚ) :=
    {v : Fin 4 → ℚ | ∃ xy ∈ R, ∀ j, v j = ((alphaFive j (xy.1 j) - alphaFive j (xy.2 j) : ℤ) : ℚ)}
  let W : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ S_gen
  change Module.finrank ℚ W = 1 ∨ Module.finrank ℚ W = 2
  have hv₀_mem : diffVecQ xy₀ ∈ W :=
    Submodule.subset_span ⟨xy₀, hxy₀_mem, fun _ => rfl⟩
  have hv₀_ne : diffVecQ xy₀ ≠ 0 := by
    intro hz
    apply hxy₀_ne
    funext j
    have hj := congrFun hz j
    rw [diffVecQ_apply, Pi.zero_apply, sub_eq_zero] at hj
    exact Fin.ext (by exact_mod_cast hj)
  have hpos : 0 < Module.finrank ℚ W :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨diffVecQ xy₀, hv₀_mem⟩, Subtype.coe_ne_coe.mp hv₀_ne⟩
  have hW_prop : ∀ v ∈ W, v i₀ = 0 ∧ v 0 + v 1 + v 2 + v 3 = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro u ⟨xy, hxy, hu⟩
      have hprod := mem_phiFive_pair hR_sub hxy
      have hx_deg := ((phiFive_eq_nonzero_moment_deg_eight xy.1).mp hprod.1).1
      have hy_deg := ((phiFive_eq_nonzero_moment_deg_eight xy.2).mp hprod.2).1
      rw [sum_deg_eq_tuple4] at hx_deg hy_deg
      have hu_eq : ∀ j, u j = ((xy.1 j).1 : ℚ) - ((xy.2 j).1 : ℚ) := by
        intro j; rw [hu j, alphaFive_sub]; push_cast; rfl
      refine ⟨?_, ?_⟩
      · rw [hu_eq i₀, hi₀ xy hxy, sub_self]
      · simp only [hu_eq]
        have hx_q : (((xy.1 0).1 : ℚ) + ((xy.1 1).1 : ℚ) + ((xy.1 2).1 : ℚ) + ((xy.1 3).1 : ℚ)) = 8 := by
          exact_mod_cast hx_deg
        have hy_q : (((xy.2 0).1 : ℚ) + ((xy.2 1).1 : ℚ) + ((xy.2 2).1 : ℚ) + ((xy.2 3).1 : ℚ)) = 8 := by
          exact_mod_cast hy_deg
        linarith
    · simp
    · intro x y _ _ hx hy
      exact ⟨by simp [hx.1, hy.1], by simp only [Pi.add_apply]; linarith [hx.2, hy.2]⟩
    · intro c x _ hx
      refine ⟨by simp [hx.1], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      calc c * x 0 + c * x 1 + c * x 2 + c * x 3
          = c * (x 0 + x 1 + x 2 + x 3) := by ring
        _ = 0 := by rw [hx.2, mul_zero]
  let proj2 : W →ₗ[ℚ] (ℚ × ℚ) :=
    match i₀ with
    | ⟨0, _⟩ =>
      { toFun := fun u => (u.1 1, u.1 2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | ⟨1, _⟩ =>
      { toFun := fun u => (u.1 0, u.1 2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | ⟨2, _⟩ =>
      { toFun := fun u => (u.1 0, u.1 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | ⟨3, _⟩ =>
      { toFun := fun u => (u.1 0, u.1 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hprop := hW_prop u.1 u.2
    apply Subtype.ext
    funext j
    fin_cases i₀
    · rcases Prod.ext_iff.mp hu with ⟨hu1, hu2⟩
      dsimp [proj2] at hprop hu1 hu2
      fin_cases j <;> dsimp <;> linarith [hprop.1, hprop.2, hu1, hu2]
    · rcases Prod.ext_iff.mp hu with ⟨hu1, hu2⟩
      dsimp [proj2] at hprop hu1 hu2
      fin_cases j <;> dsimp <;> linarith [hprop.1, hprop.2, hu1, hu2]
    · rcases Prod.ext_iff.mp hu with ⟨hu1, hu2⟩
      dsimp [proj2] at hprop hu1 hu2
      fin_cases j <;> dsimp <;> linarith [hprop.1, hprop.2, hu1, hu2]
    · rcases Prod.ext_iff.mp hu with ⟨hu1, hu2⟩
      dsimp [proj2] at hprop hu1 hu2
      fin_cases j <;> dsimp <;> linarith [hprop.1, hprop.2, hu1, hu2]
  have hle : Module.finrank ℚ W ≤ 2 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    have h2 : Module.finrank ℚ (ℚ × ℚ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  omega

private lemma exists_diag_coupling_of_diag_mem
    {R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))}
    (hdiag : ∀ x ∈ phiFive, (x, x) ∈ R)
    (P : phiFive → ℝ) (hP : IsProb P) :
    ∃ Q : R → ℝ, InAVZCoupling phiFive P R Q := by
  let diagEmb : phiFive → R := fun x => ⟨(x.1, x.1), hdiag x.1 x.2⟩
  let Q₀ : R → ℝ := fun xy => massOf P diagEmb xy
  have hQ₀_nonneg : ∀ xy : R, 0 ≤ Q₀ xy := fun xy => massOf_nonneg hP.nonneg diagEmb xy
  have hQ₀_sum : (∑ xy : R, Q₀ xy) = 1 := by
    change (∑ xy ∈ (Finset.univ : Finset R), massOf P diagEmb xy) = 1
    rw [sum_massOf_superset P diagEmb (Finset.subset_univ _), hP.sum_eq_one]
  refine ⟨Q₀, ⟨hQ₀_nonneg, hQ₀_sum⟩, fun j v => ?_⟩
  have hleft : massOf Q₀ (fun xy => xy.1.1 j) v = massOf P (fun x => x.1 j) v := by
    have hc := massOf_comp P diagEmb (fun xy : R => xy.1.1 j) v (Finset.subset_univ _)
    exact hc.symm
  have hright : massOf Q₀ (fun xy => xy.1.2 j) v = massOf P (fun x => x.1 j) v := by
    have hc := massOf_comp P diagEmb (fun xy : R => xy.1.2 j) v (Finset.subset_univ _)
    exact hc.symm
  exact ⟨hleft, hright⟩

/-- Non-vacuity guard (`R2`): for any probability law `P` on `Φ₅`, the leg-`0` collision relation
    belongs to `InAVZRel phiFive` and supports the diagonal coupling `Δ_* P`. -/
private lemma exists_nonvacuous_rel_coupling (P : phiFive → ℝ) (hP : IsProb P) :
    ∃ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)),
      InAVZRel phiFive R ∧ ∃ Q : R → ℝ, InAVZCoupling phiFive P R Q := by
  let R₀ : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)) :=
    (phiFive ×ˢ phiFive).filter (fun xy => xy.1 0 = xy.2 0)
  have hR₀_rel : InAVZRel phiFive R₀ := by
    refine ⟨?_, ?_, ⟨0, fun xy hxy => (Finset.mem_filter.mp hxy).2⟩⟩
    · intro xy hxy
      have h1 : xy ∈ R₀ := hxy
      have h2 : xy ∈ phiFive ×ˢ phiFive := (Finset.mem_filter.mp h1).1
      exact Set.mem_prod.mpr (Finset.mem_product.mp h2)
    · by_contra hall_eq
      have hinj : Set.InjOn (fun x : Fin 4 → Fin 5 => x 0) (phiFive : Set (Fin 4 → Fin 5)) := by
        intro x hx y hy hxy
        have hmem : (x, y) ∈ R₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
        by_contra hne
        exact hall_eq ⟨(x, y), hmem, hne⟩
      have hcard := Finset.card_le_card_of_injOn (s := phiFive) (t := Finset.univ)
        (fun x : Fin 4 → Fin 5 => x 0) (fun _ _ => Finset.mem_univ _) hinj
      rw [card_phiFive, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  have hdiag : ∀ x ∈ phiFive, (x, x) ∈ R₀ := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
  exact ⟨R₀, hR₀_rel, exists_diag_coupling_of_diag_mem hdiag P hP⟩

/-- Pushforward of a coupling `Q` on `R ⊆ Φ₅ × Φ₅` to its left and right `Φ₅`-marginals. -/
private lemma coupling_proj_mem_unifMargFive
    {P : phiFive → ℝ} (hP : P ∈ UnifMargSetFive)
    {R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))}
    (hR_sub : (R : Set _) ⊆ (phiFive ×ˢ phiFive : Set _))
    {Q : R → ℝ} (hQ : InAVZCoupling phiFive P R Q) :
    (fun x : phiFive => massOf Q (fun xy => ⟨xy.1.1, (mem_phiFive_pair hR_sub xy.2).1⟩) x) ∈
      UnifMargSetFive ∧
    (fun y : phiFive => massOf Q (fun xy => ⟨xy.1.2, (mem_phiFive_pair hR_sub xy.2).2⟩) y) ∈
      UnifMargSetFive := by
  let fstPhi : R → phiFive := fun xy => ⟨xy.1.1, (mem_phiFive_pair hR_sub xy.2).1⟩
  let sndPhi : R → phiFive := fun xy => ⟨xy.1.2, (mem_phiFive_pair hR_sub xy.2).2⟩
  refine ⟨⟨fun x => massOf_nonneg hQ.1.nonneg fstPhi x, ?_, ?_⟩,
          ⟨fun y => massOf_nonneg hQ.1.nonneg sndPhi y, ?_, ?_⟩⟩
  · change (∑ x ∈ (Finset.univ : Finset phiFive), massOf Q fstPhi x) = 1
    rw [sum_massOf_superset Q fstPhi (Finset.subset_univ _), hQ.1.sum_eq_one]
  · intro j v
    have hc := massOf_comp Q fstPhi (fun x : phiFive => x.1 j) v (Finset.subset_univ _)
    have h2 : massOf (fun x : phiFive => massOf Q fstPhi x) (fun x => x.1 j) v =
        ∑ x ∈ (Finset.univ : Finset phiFive).filter (fun x : phiFive => x.1 j = v),
          massOf Q fstPhi x := rfl
    rw [h2, ← hc]
    exact (hQ.2 j v).1.trans (hP.2.2 j v)
  · change (∑ y ∈ (Finset.univ : Finset phiFive), massOf Q sndPhi y) = 1
    rw [sum_massOf_superset Q sndPhi (Finset.subset_univ _), hQ.1.sum_eq_one]
  · intro j v
    have hc := massOf_comp Q sndPhi (fun y : phiFive => y.1 j) v (Finset.subset_univ _)
    have h2 : massOf (fun y : phiFive => massOf Q sndPhi y) (fun y => y.1 j) v =
        ∑ y ∈ (Finset.univ : Finset phiFive).filter (fun y : phiFive => y.1 j = v),
          massOf Q sndPhi y := rfl
    rw [h2, ← hc]
    exact (hQ.2 j v).2.trans (hP.2.2 j v)

/-- Rank-1 non-swap fiber bound: if a nonzero vector `v₀ ∈ ℚ⁴` has `v₀ i₀ = 0`, `∑ v₀ = 0`, and all
    three coordinates `j ≠ i₀` nonzero, then for every `x : Fin 4 → Fin 5` at most `3` points
    `y ∈ Φ₅` lie on `{y | ∃ t : ℚ, diffVecQ (x, y) = t • v₀}`. -/
private lemma rank_one_nonswap_fiber_le_three
    {i₀ : Fin 4} {v₀ : Fin 4 → ℚ}
    (_hv₀_ne : v₀ ≠ 0) (hv₀_i0 : v₀ i₀ = 0)
    (hv₀_nz : ∀ j : Fin 4, j ≠ i₀ → v₀ j ≠ 0)
    {R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5))}
    (hR_sub : (R : Set _) ⊆ (phiFive ×ˢ phiFive : Set _))
    (hR_line : ∀ xy ∈ R, ∃ t : ℚ, diffVecQ xy = t • v₀)
    (x : phiFive) :
    (Finset.univ.filter (fun xy : R =>
      (⟨xy.1.1, (mem_phiFive_pair hR_sub xy.2).1⟩ : phiFive) = x)).card ≤ 3 := by
  obtain ⟨j_max, _, hj_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin 4 => |v₀ j|) ⟨0, Finset.mem_univ 0⟩
  let S : Finset R := Finset.univ.filter (fun xy : R =>
    (⟨xy.1.1, (mem_phiFive_pair hR_sub xy.2).1⟩ : phiFive) = x)
  let bucket : S → Fin 3 := fun z => ⟨(z.1.1.2 j_max).1 / 2, by have := (z.1.1.2 j_max).2; omega⟩
  have hinj : Function.Injective bucket := by
    intro z₁ z₂ hbuck
    by_contra hne
    have hxy_ne : z₁.1.1 ≠ z₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
    have hx₁ : z₁.1.1.1 = x.1 := congrArg Subtype.val (Finset.mem_filter.mp z₁.2).2
    have hx₂ : z₂.1.1.1 = x.1 := congrArg Subtype.val (Finset.mem_filter.mp z₂.2).2
    have hy_ne : z₁.1.1.2 ≠ z₂.1.1.2 := by
      intro hy
      apply hxy_ne
      exact Prod.ext (hx₁.trans hx₂.symm) hy
    obtain ⟨t₁, ht₁⟩ := hR_line z₁.1 z₁.1.2
    obtain ⟨t₂, ht₂⟩ := hR_line z₂.1 z₂.1.2
    let y₁ := z₁.1.1.2
    let y₂ := z₂.1.1.2
    have hy₁_phi : y₁ ∈ phiFive := (mem_phiFive_pair hR_sub z₁.1.2).2
    have hy₂_phi : y₂ ∈ phiFive := (mem_phiFive_pair hR_sub z₂.1.2).2
    have hdiff : ∀ j : Fin 4,
        ((y₂ j).1 : ℚ) - ((y₁ j).1 : ℚ) = (t₁ - t₂) * v₀ j := by
      intro j
      have h1 := congrFun ht₁ j
      have h2 := congrFun ht₂ j
      rw [diffVecQ_apply, hx₁] at h1
      rw [diffVecQ_apply, hx₂] at h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      linarith
    have htt_ne : t₁ - t₂ ≠ 0 := by
      intro htt0
      apply hy_ne
      funext j
      have hj := hdiff j
      rw [htt0, zero_mul, sub_eq_zero] at hj
      exact Fin.ext (by exact_mod_cast hj.symm)
    let d : Fin 4 → ℤ := fun j => ((y₂ j).1 : ℤ) - ((y₁ j).1 : ℤ)
    have hd_q : ∀ j : Fin 4, (d j : ℚ) = (t₁ - t₂) * v₀ j := by
      intro j
      simp only [d, Int.cast_sub, Int.cast_natCast]
      exact hdiff j
    have hd_i0 : d i₀ = 0 := by
      have h := hd_q i₀
      rw [hv₀_i0, mul_zero] at h
      exact_mod_cast h
    have hd_nz : ∀ j : Fin 4, j ≠ i₀ → d j ≠ 0 := by
      intro j hj hd0
      have h := hd_q j
      rw [hd0, Int.cast_zero] at h
      exact mul_ne_zero htt_ne (hv₀_nz j hj) h.symm
    have hd_sum : d 0 + d 1 + d 2 + d 3 = 0 := by
      have hs₁ := ((phiFive_eq_nonzero_moment_deg_eight y₁).mp hy₁_phi).1
      have hs₂ := ((phiFive_eq_nonzero_moment_deg_eight y₂).mp hy₂_phi).1
      rw [sum_deg_eq_tuple4] at hs₁ hs₂
      simp only [d]
      omega
    have hex_ge2 : ∃ j₁ : Fin 4, 2 ≤ |d j₁| := by
      by_contra hall1
      have h0 : |d 0| < 2 := not_le.mp (fun h => hall1 ⟨0, h⟩)
      have h1 : |d 1| < 2 := not_le.mp (fun h => hall1 ⟨1, h⟩)
      have h2 : |d 2| < 2 := not_le.mp (fun h => hall1 ⟨2, h⟩)
      have h3 : |d 3| < 2 := not_le.mp (fun h => hall1 ⟨3, h⟩)
      rw [abs_lt] at h0 h1 h2 h3
      fin_cases i₀
      · have nz1 := hd_nz 1 (by decide)
        have nz2 := hd_nz 2 (by decide)
        have nz3 := hd_nz 3 (by decide)
        dsimp at hd_i0
        omega
      · have nz0 := hd_nz 0 (by decide)
        have nz2 := hd_nz 2 (by decide)
        have nz3 := hd_nz 3 (by decide)
        dsimp at hd_i0
        omega
      · have nz0 := hd_nz 0 (by decide)
        have nz1 := hd_nz 1 (by decide)
        have nz3 := hd_nz 3 (by decide)
        dsimp at hd_i0
        omega
      · have nz0 := hd_nz 0 (by decide)
        have nz1 := hd_nz 1 (by decide)
        have nz2 := hd_nz 2 (by decide)
        dsimp at hd_i0
        omega
    obtain ⟨j₁, hj₁_ge2⟩ := hex_ge2
    have hmax_le : |(d j₁ : ℚ)| ≤ |(d j_max : ℚ)| := by
      rw [hd_q j₁, hd_q j_max, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hj_max j₁ (Finset.mem_univ j₁)) (abs_nonneg _)
    have hjmax_ge2 : 2 ≤ |d j_max| := by
      have hq : (2 : ℚ) ≤ |(d j_max : ℚ)| := by
        calc (2 : ℚ) ≤ ((|d j₁| : ℤ) : ℚ) := by exact_mod_cast hj₁_ge2
          _ = |(d j₁ : ℚ)| := by push_cast; rfl
          _ ≤ |(d j_max : ℚ)| := hmax_le
      have hq' : ((2 : ℤ) : ℚ) ≤ ((|d j_max| : ℤ) : ℚ) := by simpa using hq
      exact Int.cast_le.mp hq'
    have hdiv_eq : (y₁ j_max).1 / 2 = (y₂ j_max).1 / 2 := congrArg Fin.val hbuck
    have hb₁ := (y₁ j_max).2
    have hb₂ := (y₂ j_max).2
    rcases le_abs.mp hjmax_ge2 with hge | hge <;> dsimp [d] at hge <;> omega
  have hcard := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_coe, Fintype.card_fin] at hcard

/-- Existence of a max-entropy uniform-marginal law `P` on `Φ₅` satisfying:
    1. `log₂ 5 ≤ H₂(P)` (`B1` R-free premise),
    2. `∃ (R, Q)` satisfying `InAVZRel` and `InAVZCoupling` (`R2` non-vacuity guard),
    3. Every admissible `(R, Q)` satisfies AVZ's inequality at `B = log₂ 5`. -/
theorem exists_optimal_law_discharging_avz_five :
    ∃ P : phiFive → ℝ,
      IsProb P ∧
      Real.logb 2 5 ≤ entBits P id ∧
      (∃ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)),
        InAVZRel phiFive R ∧
        ∃ Q : R → ℝ, InAVZCoupling phiFive P R Q) ∧
      (∀ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)),
        InAVZRel phiFive R →
        ∀ Q : R → ℝ, InAVZCoupling phiFive P R Q →
          Real.logb 2 5 ≤
            entBits P id - 2 * ((entBits Q id - entBits P id) / (avzDiffRank alphaFive R : ℝ))) := by
  obtain ⟨pStar, hpStar_mem, hpStar_max, hpStar_lb⟩ := exists_max_ent_unifMargFive
  have hpStar_prob : IsProb pStar := ⟨hpStar_mem.1, hpStar_mem.2.1⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := (199 : ℝ) / 15600
  have hc_pos : 0 < c := by positivity
  have hcinv_log : Real.log (c⁻¹) ≤ ent pStar id := by
    rwa [Real.log_inv]
  have hlog45 : Real.log 5 + 2 * Real.log 3 ≤ ent pStar id := by
    have h45_lt : (45 : ℝ) < c⁻¹ := by unfold c; norm_num
    have hlog_lt : Real.log 45 ≤ Real.log (c⁻¹) :=
      Real.log_le_log (by norm_num) (le_of_lt h45_lt)
    have h45_eq : Real.log (45 : ℝ) = Real.log 5 + 2 * Real.log 3 := by
      have hsplit : (45 : ℝ) = 5 * 3 ^ 2 := by norm_num
      rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    linarith
  have hlog281 : Real.log 5 + 2 * Real.log 281 ≤ 3 * ent pStar id := by
    have h281_lt : (5 : ℝ) * (281 : ℝ) ^ 2 < (c⁻¹) ^ 3 := by unfold c; norm_num
    have hlog_lt : Real.log ((5 : ℝ) * (281 : ℝ) ^ 2) ≤ Real.log ((c⁻¹) ^ 3) :=
      Real.log_le_log (by positivity) (le_of_lt h281_lt)
    have hlhs : Real.log ((5 : ℝ) * (281 : ℝ) ^ 2) = Real.log 5 + 2 * Real.log 281 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    have hrhs : Real.log ((c⁻¹) ^ 3) = 3 * Real.log (c⁻¹) := by
      rw [Real.log_pow]
      ring
    rw [hlhs, hrhs] at hlog_lt
    linarith
  have hB1 : Real.logb 2 5 ≤ entBits pStar id := by
    unfold Real.logb entBits
    rw [div_le_div_iff_of_pos_right hlog2_pos]
    have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨pStar, hpStar_prob, hB1, exists_nonvacuous_rel_coupling pStar hpStar_prob, ?_⟩
  intro R hR Q hQ
  have hrank := avzDiffRank_mem_one_two hR
  rcases hR with ⟨hR_sub, ⟨xy₀, hxy₀_mem, hxy₀_ne⟩, ⟨i₀, hi₀⟩⟩
  let fstPhi : R → phiFive := fun xy => ⟨xy.1.1, (mem_phiFive_pair hR_sub xy.2).1⟩
  let sndPhi : R → phiFive := fun xy => ⟨xy.1.2, (mem_phiFive_pair hR_sub xy.2).2⟩
  have hprojs := coupling_proj_mem_unifMargFive hpStar_mem hR_sub hQ
  have hQ₁_le : ent Q fstPhi ≤ ent pStar id := by
    have heq : ent Q fstPhi = ent (fun x : phiFive => massOf Q fstPhi x) id :=
      ent_eq_of_massOf_eq fun x => (massOf_id _ x).symm
    rw [heq]
    exact hpStar_max _ hprojs.1
  have hQ₂_le : ent Q sndPhi ≤ ent pStar id := by
    have heq : ent Q sndPhi = ent (fun y : phiFive => massOf Q sndPhi y) id :=
      ent_eq_of_massOf_eq fun y => (massOf_id _ y).symm
    rw [heq]
    exact hpStar_max _ hprojs.2
  rcases hrank with hr1 | hr2
  · -- Case `r(R) = 1`
    rw [hr1, Nat.cast_one, div_one]
    unfold Real.logb entBits
    suffices hnat : Real.log 5 ≤ ent pStar id - 2 * (ent Q id - ent pStar id) by
      have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlog2_pos)
      calc Real.log 5 / Real.log 2 ≤
            (ent pStar id - 2 * (ent Q id - ent pStar id)) / Real.log 2 := hdiv
        _ = ent pStar id / Real.log 2 -
            2 * (ent Q id / Real.log 2 - ent pStar id / Real.log 2) := by ring
    let S_gen : Set (Fin 4 → ℚ) :=
      {v : Fin 4 → ℚ | ∃ xy ∈ R, ∀ j, v j = ((alphaFive j (xy.1 j) - alphaFive j (xy.2 j) : ℤ) : ℚ)}
    let W : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ S_gen
    let v₀ : Fin 4 → ℚ := diffVecQ xy₀
    have hv₀_mem : v₀ ∈ W := Submodule.subset_span ⟨xy₀, hxy₀_mem, fun _ => rfl⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz
      apply hxy₀_ne
      funext j
      have hj : diffVecQ xy₀ j = 0 := by simpa using congrFun hz j
      rw [diffVecQ_apply, sub_eq_zero] at hj
      exact Fin.ext (by exact_mod_cast hj)
    have hspan_eq : Submodule.span ℚ ({v₀} : Set (Fin 4 → ℚ)) = W := by
      have hle_sub : Submodule.span ℚ ({v₀} : Set (Fin 4 → ℚ)) ≤ W :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)
      exact Submodule.eq_of_le_of_finrank_eq hle_sub
        ((finrank_span_singleton hv₀_ne).trans hr1.symm)
    have hR_line : ∀ xy ∈ R, ∃ t : ℚ, diffVecQ xy = t • v₀ := by
      intro xy hxy
      have hmem : diffVecQ xy ∈ Submodule.span ℚ ({v₀} : Set (Fin 4 → ℚ)) := by
        rw [hspan_eq]
        exact Submodule.subset_span ⟨xy, hxy, fun _ => rfl⟩
      rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
      exact ⟨t, ht.symm⟩
    have hv₀_i0 : v₀ i₀ = 0 := by
      change diffVecQ xy₀ i₀ = 0
      rw [diffVecQ_apply, hi₀ xy₀ hxy₀_mem, sub_self]
    by_cases hswap : ∃ j₁ : Fin 4, ∃ j₂ : Fin 4, j₁ ≠ j₂ ∧ v₀ j₁ = 0 ∧ v₀ j₂ = 0
    · -- Swap subcase: two coordinates of `v₀` vanish, so `R.card ≤ 281`
      rcases hswap with ⟨j₁, j₂, hj_ne, hv₁, hv₂⟩
      have hR_le_281 : R.card ≤ 281 := by
        have hsub281 : R ⊆ (phiFive ×ˢ phiFive).filter
            (fun xy => xy.1 j₁ = xy.2 j₁ ∧ xy.1 j₂ = xy.2 j₂) := by
          intro xy hxy
          rw [Finset.mem_filter]
          have hpair := mem_phiFive_pair hR_sub hxy
          refine ⟨Finset.mem_product.mpr hpair, ?_, ?_⟩
          · obtain ⟨t, ht⟩ := hR_line xy hxy
            have hj := congrFun ht j₁
            rw [diffVecQ_apply, Pi.smul_apply, smul_eq_mul, hv₁, mul_zero, sub_eq_zero] at hj
            exact Fin.ext (by exact_mod_cast hj)
          · obtain ⟨t, ht⟩ := hR_line xy hxy
            have hj := congrFun ht j₂
            rw [diffVecQ_apply, Pi.smul_apply, smul_eq_mul, hv₂, mul_zero, sub_eq_zero] at hj
            exact Fin.ext (by exact_mod_cast hj)
        exact (Finset.card_le_card hsub281).trans (pair_collision_card_le_281 hj_ne)
      have hentQ_le : ent Q id ≤ Real.log 281 := by
        have h1 := ent_id_le_log_card R hQ.1
        have h2 : Real.log (R.card : ℝ) ≤ Real.log 281 := by
          have hR_pos : 0 < (R.card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨xy₀, hxy₀_mem⟩)
          exact Real.log_le_log hR_pos (by exact_mod_cast hR_le_281)
        exact h1.trans h2
      linarith
    · -- Non-swap subcase: all three coordinates `j ≠ i₀` of `v₀` are nonzero, so fibers have size `≤ 3`
      have hv₀_nz : ∀ j : Fin 4, j ≠ i₀ → v₀ j ≠ 0 := by
        intro j hj hz
        exact hswap ⟨j, i₀, hj, hz, hv₀_i0⟩
      have hfib3 : ∀ x : phiFive, (Finset.univ.filter (fun xy : R => fstPhi xy = x)).card ≤ 3 :=
        rank_one_nonswap_fiber_le_three hv₀_ne hv₀_i0 hv₀_nz hR_sub hR_line
      have hentQ_le : ent Q id ≤ ent Q fstPhi + Real.log 3 :=
        ent_id_le_ent_add_log_three hQ.1 fstPhi hfib3
      linarith
  · -- Case `r(R) = 2` (tight zero-slack subadditivity from optimality of `pStar`)
    rw [hr2]
    unfold Real.logb entBits
    suffices hnat : Real.log 5 ≤ 2 * ent pStar id - ent Q id by
      have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlog2_pos)
      have hr2_cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hr2_cast]
      calc Real.log 5 / Real.log 2 ≤ (2 * ent pStar id - ent Q id) / Real.log 2 := hdiv
        _ = ent pStar id / Real.log 2 -
            2 * ((ent Q id / Real.log 2 - ent pStar id / Real.log 2) / 2) := by ring
    have hcond := ent_cond_comp_le hQ.1 fstPhi sndPhi (fun x : phiFive => x.1 i₀)
    have hpair_id : ent Q (fun xy => (fstPhi xy, sndPhi xy)) = ent Q id := by
      refine ent_comp_injective Q id (f := fun xy : R => (fstPhi xy, sndPhi xy)) ?_
      intro xy₁ xy₂ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    have hpair_snd : ent Q (fun xy => ((fstPhi xy).1 i₀, sndPhi xy)) = ent Q sndPhi := by
      have heq_fn : (fun xy : R => ((fstPhi xy).1 i₀, sndPhi xy)) =
          fun xy : R => ((sndPhi xy).1 i₀, sndPhi xy) := by
        funext xy
        exact Prod.ext (hi₀ xy.1 xy.2) rfl
      rw [heq_fn]
      exact ent_comp_injective Q sndPhi (f := fun y : phiFive => (y.1 i₀, y))
        (fun _ _ h => (Prod.mk.inj h).2)
    have hshared_unif : ent Q (fun xy => (fstPhi xy).1 i₀) = Real.log 5 := by
      refine ent_uniform_fin5 (fun xy : R => (fstPhi xy).1 i₀) fun v => ?_
      exact (hQ.2 i₀ v).1.trans (hpStar_mem.2.2 i₀ v)
    rw [hpair_id, hpair_snd, hshared_unif] at hcond
    linarith

end OptimalLawAndRank

end FourAP
