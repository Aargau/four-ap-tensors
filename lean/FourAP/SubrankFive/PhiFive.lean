import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Target `2(a)` — Tight Minimal-Degree Slice `Φ₅` of the 4-AP Moment Tensor at `p = 5`

Proves with pure kernel reduction (`decide` only, zero `native_decide`):
1. `card_sliceEightFive`: the degree-`8` slice `S₅ ⊆ (Fin 5)⁴` has `85` tuples.
2. `card_phiFive`: the nonzero-moment slice `Φ₅ = {i ∈ S₅ : M₅(i) ≠ 0}` has `79` tuples.
3. `phiFive_eq_nonzero_moment_deg_eight`: exact membership characterization of `Φ₅`.
4. `momentFive_eq_zero_of_sum_lt_eight`: `M₅(i) = 0` whenever `i₀ + i₁ + i₂ + i₃ < 8`.
5. `pair_collision_card_le_281`: for any two distinct legs `j₁ ≠ j₂`, at most `281` ordered pairs
   in `Φ₅ × Φ₅` agree on both `j₁` and `j₂`.
-/

namespace FourAP

open scoped BigOperators

/-- Vandermonde moment entry `M₅(i) = ∑_{a,d ∈ 𝔽₅} a^{i₀}(a+d)^{i₁}(a+2d)^{i₂}(a+3d)^{i₃}` in `ZMod 5`. -/
def momentFive (i : Fin 4 → Fin 5) : ZMod 5 :=
  ∑ a : ZMod 5, ∑ d : ZMod 5,
    (a ^ (i 0).1) * ((a + d) ^ (i 1).1) *
    ((a + (2 : ZMod 5) * d) ^ (i 2).1) * ((a + (3 : ZMod 5) * d) ^ (i 3).1)

/-- Degree-8 tight slice `S₅ = {i ∈ {0..4}⁴ : i₀ + i₁ + i₂ + i₃ = 8}` (85 tuples). -/
def sliceEightFive : Finset (Fin 4 → Fin 5) :=
  Finset.univ.filter (fun i => (∑ j : Fin 4, (i j).1) = 8)

/-- Nonzero-moment slice support `Φ₅ = {i ∈ S₅ : M₅(i) ≠ 0}` (79 tuples). -/
def phiFive : Finset (Fin 4 → Fin 5) :=
  sliceEightFive.filter (fun i => momentFive i ≠ 0)

section FastKernelBridge

/-- Unrolled 5-term `ℕ` sum for fast kernel WHNF reduction. -/
def sum5Nat (g : Fin 5 → ℕ) : ℕ :=
  g 0 + g 1 + g 2 + g 3 + g 4

lemma sum_fin5_nat_eq (g : Fin 5 → ℕ) : (∑ x : Fin 5, g x) = sum5Nat g := by
  rw [Fin.sum_univ_five]
  rfl

/-- Fast `ℕ`-valued moment modulo `5` on explicit `4`-tuples. -/
def momentFiveNat4 (q : Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℕ :=
  (sum5Nat fun a => sum5Nat fun d =>
    (a.1 ^ q.1.1) * (((a.1 + d.1) % 5) ^ q.2.1.1) *
    (((a.1 + 2 * d.1) % 5) ^ q.2.2.1.1) * (((a.1 + 3 * d.1) % 5) ^ q.2.2.2.1)) % 5

/-- Equivalence between explicit `4`-tuples `(Fin 5)⁴` and functions `Fin 4 → Fin 5`. -/
def tuple4Equiv : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun i := (i 0, i 1, i 2, i 3)
  left_inv q := by rcases q with ⟨i0, i1, i2, i3⟩; rfl
  right_inv i := by ext j; fin_cases j <;> rfl

/-- Equivalence between `Fin 5` and `ZMod 5` via natural cast / `.val`. -/
def fin5EquivZMod5 : Fin 5 ≃ ZMod 5 where
  toFun x := (x.1 : ZMod 5)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv x := by
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]
  right_inv z := by
    simp

lemma momentFive_eq_natCast (i : Fin 4 → Fin 5) :
    momentFive i = ((momentFiveNat4 (tuple4Equiv.symm i) : ℕ) : ZMod 5) := by
  unfold momentFive momentFiveNat4
  rw [ZMod.natCast_mod]
  rw [← fin5EquivZMod5.sum_comp]
  simp_rw [← fin5EquivZMod5.sum_comp]
  rw [← sum_fin5_nat_eq]
  simp_rw [← sum_fin5_nat_eq]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have h1 : (((a.1 + d.1) % 5 : ℕ) : ZMod 5) = (a.1 : ZMod 5) + (d.1 : ZMod 5) := by
    rw [ZMod.natCast_mod, Nat.cast_add]
  have h2 : (((a.1 + 2 * d.1) % 5 : ℕ) : ZMod 5) =
      (a.1 : ZMod 5) + (2 : ZMod 5) * (d.1 : ZMod 5) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h3 : (((a.1 + 3 * d.1) % 5 : ℕ) : ZMod 5) =
      (a.1 : ZMod 5) + (3 : ZMod 5) * (d.1 : ZMod 5) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [h1, h2, h3]
  rfl

lemma momentFive_eq_zero_iff (i : Fin 4 → Fin 5) :
    momentFive i = 0 ↔ momentFiveNat4 (tuple4Equiv.symm i) = 0 := by
  rw [momentFive_eq_natCast]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    have hlt : momentFiveNat4 (tuple4Equiv.symm i) < 5 := Nat.mod_lt _ (by decide)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using hval
  · intro h
    rw [h, Nat.cast_zero]

lemma sum_deg_eq_tuple4 (i : Fin 4 → Fin 5) :
    (∑ j : Fin 4, (i j).1) = (i 0).1 + (i 1).1 + (i 2).1 + (i 3).1 := by
  rw [Fin.sum_univ_four]

/-- Explicit list of all `625` tuples in `(Fin 5)⁴`. -/
def allTuplesFiveList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun i0 =>
  (List.finRange 5).flatMap fun i1 =>
  (List.finRange 5).flatMap fun i2 =>
  (List.finRange 5).map fun i3 => (i0, i1, i2, i3)

lemma mem_allTuplesFiveList (q : Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    q ∈ allTuplesFiveList := by
  rcases q with ⟨i0, i1, i2, i3⟩
  simp [allTuplesFiveList, List.mem_flatMap, List.mem_finRange]

/-- Explicit list of the `85` degree-`8` tuples in `(Fin 5)⁴`. -/
def sliceEightFastList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  allTuplesFiveList.filter fun q =>
    decide (q.1.1 + q.2.1.1 + q.2.2.1.1 + q.2.2.2.1 = 8)

/-- Explicit list of the `79` nonzero-moment degree-`8` tuples in `(Fin 5)⁴`. -/
def phiFiveFastList : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  sliceEightFastList.filter fun q =>
    decide (momentFiveNat4 q ≠ 0)

lemma nodup_sliceEightFastList : sliceEightFastList.Nodup := by decide
lemma nodup_phiFiveFastList : phiFiveFastList.Nodup := by decide

lemma sliceEightFive_eq_map :
    sliceEightFive = sliceEightFastList.toFinset.map tuple4Equiv.toEmbedding := by
  ext i
  simp only [sliceEightFive, sliceEightFastList, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, List.mem_toFinset, List.mem_filter, mem_allTuplesFiveList,
    decide_eq_true_eq, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨tuple4Equiv.symm i, ?_, tuple4Equiv.apply_symm_apply i⟩
    rw [sum_deg_eq_tuple4] at h
    exact h
  · rintro ⟨q, hq, rfl⟩
    rw [sum_deg_eq_tuple4]
    exact hq

lemma phiFive_eq_map :
    phiFive = phiFiveFastList.toFinset.map tuple4Equiv.toEmbedding := by
  ext i
  simp only [phiFive, sliceEightFive, phiFiveFastList, sliceEightFastList,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, List.mem_toFinset,
    List.mem_filter, mem_allTuplesFiveList, decide_eq_true_eq, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hdeg, hmom⟩
    refine ⟨tuple4Equiv.symm i, ⟨?_, ?_⟩, tuple4Equiv.apply_symm_apply i⟩
    · rw [sum_deg_eq_tuple4] at hdeg
      exact hdeg
    · exact mt (momentFive_eq_zero_iff i).mpr hmom
  · rintro ⟨q, ⟨hdeg, hmom⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [sum_deg_eq_tuple4]
      exact hdeg
    · intro hz
      apply hmom
      have hz' := (momentFive_eq_zero_iff (tuple4Equiv q)).mp hz
      simpa using hz'

end FastKernelBridge

theorem card_sliceEightFive : sliceEightFive.card = 85 := by
  rw [sliceEightFive_eq_map, Finset.card_map, List.toFinset_card_of_nodup nodup_sliceEightFastList]
  decide

theorem card_phiFive : phiFive.card = 79 := by
  rw [phiFive_eq_map, Finset.card_map, List.toFinset_card_of_nodup nodup_phiFiveFastList]
  decide

theorem phiFive_nonempty : phiFive.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := card_phiFive
  rw [h, Finset.card_empty] at hc
  omega

theorem phiFive_eq_nonzero_moment_deg_eight (i : Fin 4 → Fin 5) :
    i ∈ phiFive ↔ (∑ j : Fin 4, (i j).1) = 8 ∧ momentFive i ≠ 0 := by
  simp [phiFive, sliceEightFive]

private lemma momentFiveNat4_nested_lt_eight :
    ((List.finRange 5).all fun i0 =>
     (List.finRange 5).all fun i1 =>
     (List.finRange 5).all fun i2 =>
     (List.finRange 5).all fun i3 =>
       !(decide (i0.1 + i1.1 + i2.1 + i3.1 < 8)) ||
         decide (momentFiveNat4 (i0, i1, i2, i3) = 0)) = true := by
  decide

theorem momentFive_eq_zero_of_sum_lt_eight (i : Fin 4 → Fin 5)
    (hdeg : (∑ j : Fin 4, (i j).1) < 8) :
    momentFive i = 0 := by
  rw [momentFive_eq_zero_iff]
  have h0 := (List.all_eq_true.mp momentFiveNat4_nested_lt_eight) (i 0) (List.mem_finRange _)
  have h1 := (List.all_eq_true.mp h0) (i 1) (List.mem_finRange _)
  have h2 := (List.all_eq_true.mp h1) (i 2) (List.mem_finRange _)
  have h3 := (List.all_eq_true.mp h2) (i 3) (List.mem_finRange _)
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h3
  rw [sum_deg_eq_tuple4] at hdeg
  rcases h3 with hnot | hz
  · exact (hnot hdeg).elim
  · exact hz

section PairCollisions

private lemma card_filter_prod_eq_sum_fiber_sq {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset α) (π : α → β) :
    ((S ×ˢ S).filter (fun xy => π xy.1 = π xy.2)).card =
      ∑ b : β, (S.filter (fun x => π x = b)).card ^ 2 := by
  have hpart :
      (S ×ˢ S).filter (fun xy => π xy.1 = π xy.2) =
        Finset.univ.biUnion (fun b : β =>
          (S.filter (fun x => π x = b)) ×ˢ (S.filter (fun x => π x = b))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨π x, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
    · rintro ⟨b, ⟨hx, hbx⟩, ⟨hy, hby⟩⟩
      exact ⟨⟨hx, hy⟩, hbx.trans hby.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_product, sq]
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h₁ h₂
    simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.1.2.symm.trans h₂.1.2)

/-- Fast explicit tuple coordinate accessor matching `tuple4Equiv`. -/
def tuple4Get (j : Fin 4) (q : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 :=
  match j with
  | ⟨0, _⟩ => q.1
  | ⟨1, _⟩ => q.2.1
  | ⟨2, _⟩ => q.2.2.1
  | ⟨3, _⟩ => q.2.2.2

private lemma tuple4Equiv_apply_eq (j : Fin 4) (q : Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    tuple4Equiv q j = tuple4Get j q := by
  fin_cases j <;> rfl

private lemma card_phiFive_filter_pair_eq (j₁ j₂ : Fin 4) (u v : Fin 5) :
    (phiFive.filter (fun x => (x j₁, x j₂) = (u, v))).card =
      (phiFiveFastList.filter (fun q =>
        (tuple4Get j₁ q == u) && (tuple4Get j₂ q == v))).length := by
  rw [phiFive_eq_map]
  have hsub :
      (phiFiveFastList.toFinset.map tuple4Equiv.toEmbedding).filter
          (fun x => (x j₁, x j₂) = (u, v)) =
        (phiFiveFastList.filter (fun q =>
          (tuple4Get j₁ q == u) && (tuple4Get j₂ q == v))).toFinset.map
          tuple4Equiv.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, List.mem_toFinset, List.mem_filter,
      Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hu, hv⟩
      rw [tuple4Equiv_apply_eq] at hu hv
      exact ⟨q, ⟨hq, hu, hv⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hu, hv⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by rw [tuple4Equiv_apply_eq, hu], by rw [tuple4Equiv_apply_eq, hv]⟩
  rw [hsub, Finset.card_map,
    List.toFinset_card_of_nodup (nodup_phiFiveFastList.filter _)]

private def pairCollisionSumFast (j₁ j₂ : Fin 4) : ℕ :=
  sum5Nat fun u => sum5Nat fun v =>
    (phiFiveFastList.filter (fun q =>
      (tuple4Get j₁ q == u) && (tuple4Get j₂ q == v))).length ^ 2

private lemma pairCollisionSumFast_all_le_281 :
    ((List.finRange 4).all fun j₁ =>
     (List.finRange 4).all fun j₂ =>
       (j₁ == j₂) || decide (pairCollisionSumFast j₁ j₂ ≤ 281)) = true := by
  decide

/-- Maximum ordered pair count in `Φ₅ × Φ₅` agreeing on any two distinct legs is `281`
    (`281` at leg pairs `(0,3)` and `(1,2)`, `279` at the remaining four unordered pairs). -/
theorem pair_collision_card_le_281 {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) :
    ((phiFive ×ˢ phiFive).filter
      (fun xy => xy.1 j₁ = xy.2 j₁ ∧ xy.1 j₂ = xy.2 j₂)).card ≤ 281 := by
  have hrew :
      (phiFive ×ˢ phiFive).filter (fun xy => xy.1 j₁ = xy.2 j₁ ∧ xy.1 j₂ = xy.2 j₂) =
        (phiFive ×ˢ phiFive).filter (fun xy => (xy.1 j₁, xy.1 j₂) = (xy.2 j₁, xy.2 j₂)) := by
    ext xy
    simp [Prod.mk.injEq]
  rw [hrew, card_filter_prod_eq_sum_fiber_sq phiFive (fun x : Fin 4 → Fin 5 => (x j₁, x j₂))]
  rw [Fintype.sum_prod_type]
  simp_rw [card_phiFive_filter_pair_eq, sum_fin5_nat_eq]
  have h1 := (List.all_eq_true.mp pairCollisionSumFast_all_le_281) j₁ (List.mem_finRange j₁)
  have h2 := (List.all_eq_true.mp h1) j₂ (List.mem_finRange j₂)
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  rcases h2 with heq | hle
  · exact (hne heq).elim
  · exact hle

end PairCollisions

/-- Sum of a `ℕ`-valued function on `Φ₅` equals the sum over `phiFiveFastList`. -/
lemma sum_phiFive_nat (g : (Fin 5 × Fin 5 × Fin 5 × Fin 5) → ℕ) :
    (∑ x : phiFive, g (tuple4Equiv.symm x.1)) = (phiFiveFastList.map g).sum := by
  have h1 : (∑ x : phiFive, g (tuple4Equiv.symm x.1)) =
      ∑ x ∈ phiFive, g (tuple4Equiv.symm x) := by
    simpa using (Finset.sum_attach phiFive (fun x => g (tuple4Equiv.symm x)))
  rw [h1, phiFive_eq_map, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  exact List.sum_toFinset g nodup_phiFiveFastList

attribute [irreducible] sliceEightFive phiFive

end FourAP
