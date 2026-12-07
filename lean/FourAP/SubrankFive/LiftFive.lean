import FourAP.SubrankFive.AVZGeneral

set_option autoImplicit false

/-!
# Target `2(c)` — Vandermonde Basis Change, Degree Lift, `sSup` Fidelity, and Unconditional `p = 5` Theorem

Formalizes:
1. `A1`: `AVZTheorem3PhiFive`, `avzTheorem3General_implies_phiFive`, and the unconditional
   `avzTheorem3PhiFive : AVZTheorem3PhiFive` discharged from `avzTheorem3General`.
2. `4`-tensor definitions (`unitFourTensor`, `fourAPTensorFive`, `tensorKronPow`,
   `TensorRestrictsTo`, `tensorSubrank`) and `tensorSubrank` fidelity/attainment (`A2`).
3. Vandermonde basis change over any field `K` of characteristic `5`, the `(4m + 1)⁴` degree-class
   pigeonhole lift from `Φ₅^{⊠ m}` to `T_{4-AP, K}^{⊠ m}`, leg-`0` flattening upper bound `≤ 5^m`,
   and the unconditional headline theorem `four_ap_asymp_subrank_five`.
-/

namespace FourAP

open scoped BigOperators Topology

/-! ## Section 1: Unconditional `Φ₅` Instance of AVZ Theorem 3 (`A1`) -/

/-- Concrete `(k = 4, V_j = Fin 5, Φ = phiFive, α = alphaFive)` instance of AVZ Theorem 3 (`R1`). -/
def AVZTheorem3PhiFive : Prop :=
  ∀ (P : phiFive → ℝ), IsProb P → ∀ (B : ℝ),
    B ≤ entBits P id →
    (∀ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)), InAVZRel phiFive R →
      ∀ Q : R → ℝ, InAVZCoupling phiFive P R Q →
        B ≤ entBits P id - 2 * ((entBits Q id - entBits P id) / (avzDiffRank alphaFive R : ℝ))) →
    B ≤ Real.logb 2 (asympHypergraphSubrank phiFive)

/-- Discharges the structural hypotheses of `AVZTheorem3General` at `(phiFive, alphaFive)` (`R1`, `A1`). -/
theorem avzTheorem3General_implies_phiFive :
    AVZTheorem3General → AVZTheorem3PhiFive := by
  intro hGen P hP B hB hRQ
  have h4 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  have h := hGen (by decide : 2 ≤ 4) phiFive phiFive_nonempty alphaFive alphaFive_injective
    (fun a ha => alphaFive_sum_eq_zero ha) P hP B hB
  rw [h4] at h
  exact h hRQ

/-- Unconditional `Φ₅` instance of AVZ Theorem 3, discharged via `avzTheorem3General`. -/
theorem avzTheorem3PhiFive : AVZTheorem3PhiFive :=
  avzTheorem3General_implies_phiFive avzTheorem3General

/-! ## Section 2: `4`-Tensor Definitions & `tensorSubrank` Fidelity (`A2`) -/

/-- Diagonal unit `4`-tensor `⟨s⟩ = ∑_{u ∈ Fin s} e_u ⊗ e_u ⊗ e_u ⊗ e_u` over `K` (`R5`, AVZ line 714). -/
def unitFourTensor (K : Type*) [CommSemiring K] (s : ℕ) : (Fin 4 → Fin s) → K :=
  fun x => ∑ u : Fin s, ∏ j : Fin 4, if x j = u then (1 : K) else 0

/-- Unit-coefficient 4-AP tensor `T_{4-AP} = ∑_{a,d ∈ 𝔽₅} e_a ⊗ e_{a+d} ⊗ e_{a+2d} ⊗ e_{a+3d}` over `K`. -/
def fourAPTensorFive (K : Type*) [CommSemiring K] : (Fin 4 → ZMod 5) → K :=
  fun x => ∑ a : ZMod 5, ∑ d : ZMod 5,
    ∏ j : Fin 4, if x j = a + (j.1 : ZMod 5) * d then (1 : K) else 0

/-- `m`-fold Kronecker power `T^{⊠ m}` of a `4`-tensor (`R5`, AVZ line 727). -/
def tensorKronPow (K : Type*) [CommSemiring K] {I : Fin 4 → Type*}
    (T : (∀ j, I j) → K) (m : ℕ) : (∀ j, Fin m → I j) → K :=
  fun X => ∏ r : Fin m, T (fun j => X j r)

/-- Linear restriction `S ≤ T` (`S = (A₀ ⊗ A₁ ⊗ A₂ ⊗ A₃)(T)`) via four `K`-linear leg maps (`R5`, AVZ line 710). -/
def TensorRestrictsTo (K : Type*) [CommSemiring K]
    {I J : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) (S : (∀ j, J j) → K) : Prop :=
  ∃ A : ∀ j : Fin 4, (I j → K) →ₗ[K] (J j → K),
    ∀ y : ∀ j, J j,
      S y = ∑ x : ∀ j, I j, T x * ∏ j : Fin 4, A j (Pi.single (x j) 1) (y j)

/-- Tensor subrank `Q_K(T) = max {s ∈ ℕ : ⟨s⟩ ≤ T}` (`R5`, AVZ Eq. (3) line 719). -/
noncomputable def tensorSubrank (K : Type*) [CommSemiring K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) : ℕ :=
  sSup {s : ℕ | TensorRestrictsTo K T (unitFourTensor K s)}

private lemma pi_eq_sum_single {K α : Type*} [CommSemiring K] [Fintype α] [DecidableEq α]
    (g : α → K) :
    g = ∑ a : α, g a • Pi.single a (1 : K) := by
  funext b
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

private lemma linearMap_apply_eq_sum_single {K α β : Type*} [CommSemiring K]
    [Fintype α] [DecidableEq α] (L : (α → K) →ₗ[K] (β → K)) (g : α → K) (b : β) :
    L g b = ∑ a : α, g a * L (Pi.single a 1) b := by
  conv_lhs => rw [pi_eq_sum_single g]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

lemma tensorRestrictsTo_zero (K : Type*) [CommSemiring K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    TensorRestrictsTo K T (unitFourTensor K 0) :=
  ⟨fun _ => 0, fun y => Fin.elim0 (y 0)⟩

lemma tensorRestrictsTo_trans (K : Type*) [CommSemiring K]
    {I J L : Fin 4 → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    {T : (∀ j, I j) → K} {S : (∀ j, J j) → K} {U : (∀ j, L j) → K}
    (hTS : TensorRestrictsTo K T S) (hSU : TensorRestrictsTo K S U) :
    TensorRestrictsTo K T U := by
  rcases hTS with ⟨A, hA⟩
  rcases hSU with ⟨B, hB⟩
  refine ⟨fun j => (B j).comp (A j), fun z => ?_⟩
  rw [hB z]
  simp_rw [hA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hcomp : ∀ j : Fin 4,
      ((B j).comp (A j)) (Pi.single (x j) 1) (z j) =
        ∑ yj : J j, A j (Pi.single (x j) 1) yj * B j (Pi.single yj 1) (z j) :=
    fun j => linearMap_apply_eq_sum_single (B j) (A j (Pi.single (x j) 1)) (z j)
  simp_rw [hcomp]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib.symm

/-- Leg-`0` flattening rank bound over any field `K`: `⟨s⟩ ≤ T` implies `s ≤ |I₀|`. -/
lemma le_card_leg0_of_tensorRestrictsTo_unit (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {T : (∀ j, I j) → K} {s : ℕ}
    (h : TensorRestrictsTo K T (unitFourTensor K s)) :
    s ≤ Fintype.card (I 0) := by
  rcases h with ⟨A, hA⟩
  let B : (Fin s → K) →ₗ[K] (I 0 → K) :=
    { toFun := fun f i₀ =>
        ∑ v : Fin s, f v *
          ∑ x : ∀ j : Fin 4, I j,
            if x 0 = i₀ then
              T x * A 1 (Pi.single (x 1) 1) v *
                A 2 (Pi.single (x 2) 1) v * A 3 (Pi.single (x 3) 1) v
            else 0
      map_add' := fun f₁ f₂ => by
        funext i₀
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext i₀
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hleft_inv : Function.LeftInverse (A 0) B := by
    intro f
    funext u
    rw [linearMap_apply_eq_sum_single (A 0) (B f) u]
    dsimp [B]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep :
        (∑ v : Fin s, ∑ i₀ : I 0,
            f v * (∑ x : ∀ j : Fin 4, I j,
              if x 0 = i₀ then
                T x * A 1 (Pi.single (x 1) 1) v *
                  A 2 (Pi.single (x 2) 1) v * A 3 (Pi.single (x 3) 1) v
              else 0) * A 0 (Pi.single i₀ 1) u) =
          ∑ v : Fin s, f v * unitFourTensor K s ![u, v, v, v] := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [hA ![u, v, v, v]]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Fin.prod_univ_four]
      dsimp
      ring
    rw [hstep]
    have hunit : ∀ v : Fin s, unitFourTensor K s ![u, v, v, v] = if v = u then (1 : K) else 0 := by
      intro v
      unfold unitFourTensor
      rw [Finset.sum_eq_single v]
      · rw [Fin.prod_univ_four]
        dsimp
        by_cases hvu : u = v
        · subst hvu; simp
        · have hvne : v ≠ u := Ne.symm hvu
          simp [hvu, hvne]
      · intro w _ hwv
        rw [Fin.prod_univ_four]
        dsimp
        have hvw : v ≠ w := Ne.symm hwv
        simp [hvw]
      · intro hv
        exact (hv (Finset.mem_univ v)).elim
    simp_rw [hunit, mul_ite, mul_one, mul_zero]
    simp
  have hfin := LinearMap.finrank_le_finrank_of_injective hleft_inv.injective
  simpa [Module.finrank_pi] using hfin

/-- Fidelity lemma (`A2`): over any field `K`, the unit-restriction set defining `tensorSubrank K T`
    is bounded above. -/
theorem tensorSubrank_bddAbove (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    BddAbove {s : ℕ | TensorRestrictsTo K T (unitFourTensor K s)} :=
  ⟨Fintype.card (I 0), fun _ hs => le_card_leg0_of_tensorRestrictsTo_unit K hs⟩

/-- Attainment lemma (`A2`): over any field `K`, `tensorSubrank K T` is attained. -/
theorem exists_tensorRestrictsTo_eq_tensorSubrank (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    TensorRestrictsTo K T (unitFourTensor K (tensorSubrank K T)) :=
  Nat.sSup_mem ⟨0, tensorRestrictsTo_zero K T⟩ (tensorSubrank_bddAbove K T)

lemma le_tensorSubrank_of_tensorRestrictsTo_unit (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {T : (∀ j, I j) → K} {s : ℕ}
    (h : TensorRestrictsTo K T (unitFourTensor K s)) :
    s ≤ tensorSubrank K T :=
  le_csSup (tensorSubrank_bddAbove K T) h

lemma tensorSubrank_le_card_leg0 (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    tensorSubrank K T ≤ Fintype.card (I 0) :=
  le_card_leg0_of_tensorRestrictsTo_unit K (exists_tensorRestrictsTo_eq_tensorSubrank K T)

/-! ## Section 3: Vandermonde Basis Change, Kronecker Compatibility, and Degree Lift -/

section VandermondeAndLift

/-- Moment tensor `M₅` pushed into a field `K` of characteristic `5`. -/
def momentTensorFive (K : Type*) [Field K] [CharP K 5] : (Fin 4 → Fin 5) → K :=
  fun i => ZMod.castHom (dvd_refl 5) K (momentFive i)

private lemma zmod5_pow4_eq_one : ∀ z : ZMod 5, z ≠ 0 → z * z ^ 3 = 1 := by
  decide

private lemma castHomFive_ne_zero {K : Type*} [Field K] [CharP K 5]
    {z : ZMod 5} (hz : z ≠ 0) :
    ZMod.castHom (dvd_refl 5) K z ≠ 0 := by
  intro h0
  have h1 := congrArg (ZMod.castHom (dvd_refl 5) K) (zmod5_pow4_eq_one z hz)
  rw [map_mul, h0, zero_mul, map_one] at h1
  exact one_ne_zero h1.symm

/-- Vandermonde restriction `T_{4-AP, K} ≥ M_{5, K}` over any field `K` of characteristic `5`. -/
private lemma tensorRestrictsTo_fourAP_momentFive (K : Type*) [Field K] [CharP K 5] :
    TensorRestrictsTo K (fourAPTensorFive K) (momentTensorFive K) := by
  let φ : ZMod 5 →+* K := ZMod.castHom (dvd_refl 5) K
  let V : (ZMod 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := fun f d => ∑ x : ZMod 5, f x * φ (x ^ d.1)
      map_add' := fun f₁ f₂ => by
        funext d
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext d
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  refine ⟨fun _ => V, fun i => ?_⟩
  have hV_single : ∀ (x : ZMod 5) (d : Fin 5), V (Pi.single x 1) d = φ (x ^ d.1) := by
    intro x d
    dsimp [V]
    simp [Pi.single_apply]
  simp_rw [hV_single]
  unfold fourAPTensorFive
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap_inner :
      (∑ a : ZMod 5, ∑ x : Fin 4 → ZMod 5, ∑ d : ZMod 5,
          (∏ j : Fin 4, if x j = a + (j.1 : ZMod 5) * d then (1 : K) else 0) *
            ∏ j : Fin 4, φ ((x j) ^ (i j).1)) =
        ∑ a : ZMod 5, ∑ d : ZMod 5, ∑ x : Fin 4 → ZMod 5,
          (∏ j : Fin 4, if x j = a + (j.1 : ZMod 5) * d then (1 : K) else 0) *
            ∏ j : Fin 4, φ ((x j) ^ (i j).1) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap_inner]
  unfold momentTensorFive momentFive
  change φ _ = ∑ a : ZMod 5, ∑ d : ZMod 5, ∑ x : Fin 4 → ZMod 5, _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  let x₀ : Fin 4 → ZMod 5 := fun j => a + (j.1 : ZMod 5) * d
  rw [Finset.sum_eq_single x₀]
  · have hprod1 : (∏ j : Fin 4, if x₀ j = a + (j.1 : ZMod 5) * d then (1 : K) else 0) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      simp [x₀]
    rw [hprod1, one_mul, Fin.prod_univ_four]
    simp only [x₀]
    push_cast [map_mul, map_add, map_pow]
    simp [φ]
  · intro x _ hxne
    have hex : ∃ j : Fin 4, x j ≠ x₀ j := by
      by_contra hall
      apply hxne
      funext j
      by_contra hj
      exact hall ⟨j, hj⟩
    rcases hex with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin 4, if x j = a + (j.1 : ZMod 5) * d then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [x₀, hj₀])
    rw [hprod0, zero_mul]
  · intro hx₀
    exact (hx₀ (Finset.mem_univ x₀)).elim

/-- Compatibility of `TensorRestrictsTo` with `m`-fold Kronecker powers. -/
private lemma tensorRestrictsTo_kronPow (K : Type*) [CommSemiring K]
    {I J : Fin 4 → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    {T : (∀ j, I j) → K} {S : (∀ j, J j) → K}
    (h : TensorRestrictsTo K T S) (m : ℕ) :
    TensorRestrictsTo K (tensorKronPow K T m) (tensorKronPow K S m) := by
  rcases h with ⟨A, hA⟩
  let Am : ∀ j : Fin 4, ((Fin m → I j) → K) →ₗ[K] ((Fin m → J j) → K) := fun j =>
    { toFun := fun F Y => ∑ X : Fin m → I j, F X * ∏ r : Fin m, A j (Pi.single (X r) 1) (Y r)
      map_add' := fun F₁ F₂ => by
        funext Y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c F => by
        funext Y
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  refine ⟨Am, fun Y => ?_⟩
  have hAm_single : ∀ (j : Fin 4) (X : Fin m → I j) (Yj : Fin m → J j),
      Am j (Pi.single X 1) Yj = ∏ r : Fin m, A j (Pi.single (X r) 1) (Yj r) := by
    intro j X Yj
    dsimp [Am]
    simp [Pi.single_apply]
  simp_rw [hAm_single]
  unfold tensorKronPow
  simp_rw [hA (fun j => Y j _)]
  let flip : (Fin m → ∀ j : Fin 4, I j) ≃ (∀ j : Fin 4, Fin m → I j) :=
    { toFun := fun Z j r => Z r j
      invFun := fun X r j => X j r
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← flip.sum_comp]
  have hcomm_prod : ∀ Z : Fin m → ∀ j : Fin 4, I j,
      (∏ r : Fin m, T (Z r)) *
        (∏ j : Fin 4, ∏ r : Fin m, A j (Pi.single (Z r j) 1) (Y j r)) =
      ∏ r : Fin m, (T (Z r) * ∏ j : Fin 4, A j (Pi.single (Z r j) 1) (Y j r)) := by
    intro Z
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ), ← Finset.prod_mul_distrib]
  simp only [flip, Equiv.coe_fn_mk]
  simp_rw [hcomm_prod]
  exact Fintype.prod_sum (fun (r : Fin m) (x : ∀ j : Fin 4, I j) =>
    T x * ∏ j : Fin 4, A j (Pi.single (x j) 1) (Y j r))

/-- Degree-class pigeonhole lift (`§4` L218): for every `m ≥ 1` and field `K` of characteristic `5`,
    `hypergraphSubrank (Φ₅^{⊠ m}) ≤ (4m + 1)⁴ * tensorSubrank K (T_{4-AP, K}^{⊠ m})`. -/
private lemma hypergraphSubrank_le_degFactor_mul_tensorSubrank
    (K : Type*) [Field K] [CharP K 5] {m : ℕ} (hm : 1 ≤ m) :
    hypergraphSubrank (hypergraphKronPow phiFive m) ≤
      (4 * m + 1) ^ 4 * tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) := by
  obtain ⟨Ψ, hΨ, hcΨ⟩ := exists_isInducedMatching_card_eq_hypergraphSubrank (hypergraphKronPow phiFive m)
  have hΨ_pos : 1 ≤ Ψ.card := by
    rw [hcΨ]
    exact one_le_hypergraphSubrank_kronPow phiFive_nonempty m
  let degVec : (Fin 4 → Fin m → Fin 5) → (Fin 4 → Fin (4 * m + 1)) := fun X j =>
    ⟨∑ r : Fin m, (X j r).1, by
      have hle : (∑ r : Fin m, (X j r).1) ≤ ∑ _r : Fin m, 4 :=
        Finset.sum_le_sum fun r _ => Nat.le_of_lt_succ (X j r).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega⟩
  have hdeg_nonempty : (Finset.univ : Finset (Fin 4 → Fin (4 * m + 1))).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨D₀, _, hD₀_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 4 → Fin (4 * m + 1)))
    (fun D => (Ψ.filter (fun X => degVec X = D)).card) hdeg_nonempty
  let Ψ' : Finset (Fin 4 → Fin m → Fin 5) := Ψ.filter (fun X => degVec X = D₀)
  let s : ℕ := Ψ'.card
  have hpigeon : Ψ.card ≤ (4 * m + 1) ^ 4 * s := by
    have hpart : Ψ.card =
        ∑ D : Fin 4 → Fin (4 * m + 1), (Ψ.filter (fun X => degVec X = D)).card := by
      have hmaps : (Ψ : Set (Fin 4 → Fin m → Fin 5)).MapsTo degVec
          (Finset.univ : Finset (Fin 4 → Fin (4 * m + 1))) :=
        fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
      have hf := Finset.card_eq_sum_card_fiberwise hmaps
      exact hf
    rw [hpart]
    calc (∑ D : Fin 4 → Fin (4 * m + 1), (Ψ.filter (fun X => degVec X = D)).card)
        ≤ ∑ _D : Fin 4 → Fin (4 * m + 1), s :=
          Finset.sum_le_sum fun D _ => hD₀_max D (Finset.mem_univ D)
      _ = (4 * m + 1) ^ 4 * s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp [Finset.prod_const, Fintype.card_fin, smul_eq_mul]
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq0 : s = 0 := by omega
    rw [hs_eq0, mul_zero] at hpigeon
    omega
  obtain ⟨X₀, hX₀⟩ := Finset.card_pos.mp hs_pos
  have hD₀_sum : (∑ j : Fin 4, (D₀ j).1) = 8 * m := by
    have hX₀_deg : degVec X₀ = D₀ := (Finset.mem_filter.mp hX₀).2
    have hX₀_kron : X₀ ∈ hypergraphKronPow phiFive m := hΨ.1 (Finset.mem_filter.mp hX₀).1
    have hX₀_phi := (Finset.mem_filter.mp hX₀_kron).2
    have h1 : (∑ j : Fin 4, (D₀ j).1) = ∑ j : Fin 4, ∑ r : Fin m, (X₀ j r).1 := by
      rw [← hX₀_deg]
    rw [h1, Finset.sum_comm]
    have hslice : ∀ r : Fin m, (∑ j : Fin 4, (X₀ j r).1) = 8 := fun r =>
      ((phiFive_eq_nonzero_moment_deg_eight (fun j => X₀ j r)).mp (hX₀_phi r)).1
    simp_rw [hslice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- Construct restriction from `tensorKronPow K (momentTensorFive K) m` to `unitFourTensor K s`
  suffices hrest : TensorRestrictsTo K (tensorKronPow K (momentTensorFive K) m) (unitFourTensor K s) by
    have hfull : TensorRestrictsTo K (tensorKronPow K (fourAPTensorFive K) m) (unitFourTensor K s) :=
      tensorRestrictsTo_trans K
        (tensorRestrictsTo_kronPow K (tensorRestrictsTo_fourAP_momentFive K) m) hrest
    have hs_le : s ≤ tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) :=
      le_tensorSubrank_of_tensorRestrictsTo_unit K hfull
    rw [← hcΨ]
    exact hpigeon.trans (Nat.mul_le_mul_left _ hs_le)
  let e : Fin s ≃ Ψ' :=
    (Fin.castOrderIso (Fintype.card_coe Ψ').symm).toEquiv.trans (Fintype.equivFin Ψ').symm
  let scale : Fin s → K := fun u =>
    ∏ r : Fin m, momentTensorFive K (fun j => (e u).1 j r)
  have hscale_ne : ∀ u : Fin s, scale u ≠ 0 := by
    intro u
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    have hu_kron : (e u).1 ∈ hypergraphKronPow phiFive m :=
      hΨ.1 (Finset.mem_filter.mp (e u).2).1
    have hu_phi : (fun j => (e u).1 j r) ∈ phiFive := (Finset.mem_filter.mp hu_kron).2 r
    have hmom_ne : momentFive (fun j => (e u).1 j r) ≠ 0 :=
      ((phiFive_eq_nonzero_moment_deg_eight _).mp hu_phi).2
    exact castHomFive_ne_zero hmom_ne
  let A : ∀ j : Fin 4, ((Fin m → Fin 5) → K) →ₗ[K] (Fin s → K) := fun j =>
    if j = 0 then
      { toFun := fun F u => (scale u)⁻¹ * F ((e u).1 0)
        map_add' := fun F₁ F₂ => by funext u; simp [mul_add]
        map_smul' := fun c F => by funext u; simp [mul_left_comm] }
    else
      { toFun := fun F u => F ((e u).1 j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine ⟨A, fun u => ?_⟩
  let W : Fin 4 → Fin m → Fin 5 := fun j => (e (u j)).1 j
  have hA_prod : ∀ X : Fin 4 → Fin m → Fin 5,
      (∏ j : Fin 4, A j (Pi.single (X j) 1) (u j)) =
        if X = W then (scale (u 0))⁻¹ else 0 := by
    intro X
    by_cases hX : X = W
    · subst hX
      simp only [↓reduceIte, Fin.prod_univ_four]
      simp [A, W]
    · simp only [hX, ↓reduceIte]
      have hex : ∃ j : Fin 4, X j ≠ W j := by
        by_contra hall
        apply hX
        funext j
        by_contra hj
        exact hall ⟨j, hj⟩
      rcases hex with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      by_cases hj0 : j₀ = 0
      · subst hj0
        have hne0 : (e (u 0)).1 0 ≠ X 0 := Ne.symm hj₀
        simp [A, Pi.single_eq_of_ne hne0]
      · have hnej : (e (u j₀)).1 j₀ ≠ X j₀ := Ne.symm hj₀
        simp [A, hj0, Pi.single_eq_of_ne hnej]
  simp_rw [hA_prod, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ W]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hdiag : u 1 = u 0 ∧ u 2 = u 0 ∧ u 3 = u 0
  · -- Diagonal entry: `u = const (u 0)` gives `1 = 1`
    have hu_eq : ∀ j : Fin 4, u j = u 0 := by
      intro j
      fin_cases j <;> simp [hdiag.1, hdiag.2.1, hdiag.2.2]
    have hW_eq : W = (e (u 0)).1 := by
      funext j
      simp [W, hu_eq j]
    have hval_kron : tensorKronPow K (momentTensorFive K) m W = scale (u 0) := by
      rw [hW_eq]
      rfl
    have hunit_diag : unitFourTensor K s u = 1 := by
      unfold unitFourTensor
      rw [Finset.sum_eq_single (u 0)]
      · refine Finset.prod_eq_one fun j _ => ?_
        simp [hu_eq j]
      · intro w _ hwu
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [Ne.symm hwu])
      · intro hu0
        exact (hu0 (Finset.mem_univ (u 0))).elim
    rw [hunit_diag, hval_kron, mul_inv_cancel₀ (hscale_ne (u 0))]
  · -- Off-diagonal entry: both sides vanish
    have hunit_off : unitFourTensor K s u = 0 := by
      unfold unitFourTensor
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw0 : u 0 = w
      · subst hw0
        have hex : ∃ j : Fin 4, u j ≠ u 0 := by
          by_contra hall
          apply hdiag
          exact ⟨by by_contra h; exact hall ⟨1, h⟩,
                 by by_contra h; exact hall ⟨2, h⟩,
                 by by_contra h; exact hall ⟨3, h⟩⟩
        rcases hex with ⟨j₁, hj₁⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hj₁])
      · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hw0])
    rw [hunit_off]
    suffices hkron0 : tensorKronPow K (momentTensorFive K) m W = 0 by
      rw [hkron0, zero_mul]
    by_contra hkron_ne
    unfold tensorKronPow at hkron_ne
    have hall_ne : ∀ r : Fin m, momentFive (fun j => W j r) ≠ 0 := by
      intro r hm0
      have hterm0 : momentTensorFive K (fun j => W j r) = 0 := by
        unfold momentTensorFive
        rw [hm0, map_zero]
      exact hkron_ne (Finset.prod_eq_zero (Finset.mem_univ r) hterm0)
    have hall_ge8 : ∀ r : Fin m, 8 ≤ ∑ j : Fin 4, (W j r).1 := by
      intro r
      by_contra hlt
      exact hall_ne r (momentFive_eq_zero_of_sum_lt_eight _ (not_le.mp hlt))
    have hW_deg_sum : (∑ r : Fin m, ∑ j : Fin 4, (W j r).1) = ∑ _r : Fin m, 8 := by
      rw [Finset.sum_comm]
      have hj_eq : ∀ j : Fin 4, (∑ r : Fin m, (W j r).1) = (D₀ j).1 := by
        intro j
        have hmem_j : (e (u j)).1 ∈ Ψ' := (e (u j)).2
        have hdeg_j : degVec (e (u j)).1 = D₀ := (Finset.mem_filter.mp hmem_j).2
        exact congrArg Fin.val (congrFun hdeg_j j)
      simp_rw [hj_eq]
      rw [hD₀_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    have hall_eq8 : ∀ r : Fin m, (∑ j : Fin 4, (W j r).1) = 8 := by
      have hiff := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun _ : Fin m => 8) (g := fun r : Fin m => ∑ j : Fin 4, (W j r).1)
        (fun r _ => hall_ge8 r)).mp hW_deg_sum.symm
      exact fun r => (hiff r (Finset.mem_univ r)).symm
    have hW_kron : W ∈ hypergraphKronPow phiFive m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      exact (phiFive_eq_nonzero_moment_deg_eight _).mpr ⟨hall_eq8 r, hall_ne r⟩
    have hW_in_Ψ : W ∈ Ψ := by
      refine hΨ.2.1 W hW_kron fun j => ?_
      exact ⟨(e (u j)).1, (Finset.mem_filter.mp (e (u j)).2).1, rfl⟩
    have hu_eq0 : ∀ j : Fin 4, u j = u 0 := by
      intro j
      have hej_in_Ψ : (e (u j)).1 ∈ Ψ := (Finset.mem_filter.mp (e (u j)).2).1
      have he0_in_Ψ : (e (u 0)).1 ∈ Ψ := (Finset.mem_filter.mp (e (u 0)).2).1
      have hW_eq_ej : W = (e (u j)).1 := by
        by_contra hne
        exact hΨ.2.2 W hW_in_Ψ (e (u j)).1 hej_in_Ψ hne j rfl
      have hW_eq_e0 : W = (e (u 0)).1 := by
        by_contra hne
        exact hΨ.2.2 W hW_in_Ψ (e (u 0)).1 he0_in_Ψ hne 0 rfl
      exact e.injective (Subtype.ext (hW_eq_ej.symm.trans hW_eq_e0))
    exact hdiag ⟨hu_eq0 1, hu_eq0 2, hu_eq0 3⟩

/-- Elementary asymptotic root limit `((4m + 1)⁴)^{1/m} → 1` as `m → ∞`. -/
private lemma tendsto_degFactor_rpow_one :
    Filter.Tendsto (fun m : ℕ => (((4 * m + 1 : ℕ) ^ 4 : ℝ)) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds (1 : ℝ)) := by
  have hlog_div : Filter.Tendsto (fun m : ℕ => Real.log (4 * (m : ℝ) + 1) / (m : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun ε hε => ?_⟩
    · refine (Filter.eventually_ge_atTop 1).mono fun m _ => ?_
      have hnn : 0 ≤ Real.log (4 * (m : ℝ) + 1) / (m : ℝ) :=
        div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])) (Nat.cast_nonneg m)
      linarith
    · obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε ^ 2 + 1)
      refine (Filter.eventually_ge_atTop M).mono fun m hm => ?_
      have hm_gt : 16 / ε ^ 2 + 1 < (m : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hm)
      have hm_pos : 0 < (m : ℝ) := by
        have hpos_lhs : (0 : ℝ) < 16 / ε ^ 2 + 1 := by positivity
        linarith
      have hexp_half : 1 + (m : ℝ) * (ε / 2) ≤ Real.exp ((m : ℝ) * (ε / 2)) := by
        linarith [Real.add_one_le_exp ((m : ℝ) * (ε / 2))]
      have hsq_le : (1 + (m : ℝ) * (ε / 2)) ^ 2 ≤ Real.exp ((m : ℝ) * ε) := by
        have hpos_lhs : 0 ≤ 1 + (m : ℝ) * (ε / 2) := by positivity
        calc (1 + (m : ℝ) * (ε / 2)) ^ 2
            ≤ (Real.exp ((m : ℝ) * (ε / 2))) ^ 2 :=
              pow_le_pow_left₀ hpos_lhs hexp_half 2
          _ = Real.exp ((m : ℝ) * ε) := by
              rw [sq, ← Real.exp_add]
              ring_nf
      have hpoly_lt : 4 * (m : ℝ) + 1 < (1 + (m : ℝ) * (ε / 2)) ^ 2 := by
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hm_ε2 : 16 < (m : ℝ) * ε ^ 2 := by
          have h1 : 16 / ε ^ 2 < (m : ℝ) := by linarith
          rwa [div_lt_iff₀ hε2_pos] at h1
        nlinarith
      have hlt_exp : 4 * (m : ℝ) + 1 < Real.exp ((m : ℝ) * ε) := lt_of_lt_of_le hpoly_lt hsq_le
      have hlog_lt : Real.log (4 * (m : ℝ) + 1) < ε * (m : ℝ) := by
        have h := (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt_exp
        linarith
      exact (div_lt_iff₀ hm_pos).mpr hlog_lt
  have hexp_tend : Filter.Tendsto
      (fun m : ℕ => Real.exp (4 * (Real.log (4 * (m : ℝ) + 1) / (m : ℝ))))
      Filter.atTop (nhds 1) := by
    have hmul0 : Filter.Tendsto
        (fun m : ℕ => 4 * (Real.log (4 * (m : ℝ) + 1) / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hlog_div.const_mul (4 : ℝ)
    have hcomp : Filter.Tendsto
        (fun m : ℕ => Real.exp (4 * (Real.log (4 * (m : ℝ) + 1) / (m : ℝ))))
        Filter.atTop (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hmul0
    rwa [Real.exp_zero] at hcomp
  refine hexp_tend.congr' ?_
  refine (Filter.eventually_ge_atTop 1).mono fun m _ => ?_
  dsimp only
  have h1 : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < (((4 * m + 1 : ℕ) ^ 4 : ℝ)) := by
    have hp : (0 : ℕ) < (4 * m + 1) ^ 4 := by positivity
    exact_mod_cast hp
  have hcast : (((4 * m + 1 : ℕ) ^ 4 : ℝ)) = (4 * (m : ℝ) + 1) ^ 4 := by push_cast; ring
  rw [Real.rpow_def_of_pos hbase_pos, hcast, Real.log_pow]
  congr 1
  ring

/-- Unconditional headline theorem at `p = 5`: for every field `K` of characteristic `5`,
    `lim_{m → ∞} Q_K(T_{4-AP}^{⊠ m})^{1/m} = 5` and `sup_{m ≥ 1} Q_K(T_{4-AP}^{⊠ m})^{1/m} = 5`.
    Proved unconditionally with zero `sorry`, zero `native_decide`, and standard kernel axioms. -/
theorem four_ap_asymp_subrank_five
    (K : Type*) [Field K] [CharP K 5] :
    Filter.Tendsto
      (fun m : ℕ => (tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) : ℝ) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds (5 : ℝ)) ∧
    sSup ((fun m : ℕ =>
      (tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) : ℝ) ^ (m : ℝ)⁻¹) '' Set.Ici 1) = 5 := by
  -- Step 1: Lower-bound `asympHypergraphSubrank phiFive ≥ 5` via unconditional `avzTheorem3PhiFive`
  obtain ⟨pStar, hpStar_prob, hB1, _, hRQ⟩ := exists_optimal_law_discharging_avz_five
  have hlogb_ge : Real.logb 2 5 ≤ Real.logb 2 (asympHypergraphSubrank phiFive) :=
    avzTheorem3PhiFive pStar hpStar_prob (Real.logb 2 5) hB1 hRQ
  have hasymp_ge1 : 1 ≤ asympHypergraphSubrank phiFive := by
    have hmem : ((hypergraphSubrank (hypergraphKronPow phiFive 1) : ℝ) ^ (1 : ℝ)⁻¹) ∈
        (fun m : ℕ => (hypergraphSubrank (hypergraphKronPow phiFive m) : ℝ) ^ (m : ℝ)⁻¹) ''
          Set.Ici 1 := ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
    have h1 : (1 : ℝ) ≤ (hypergraphSubrank (hypergraphKronPow phiFive 1) : ℝ) ^ (1 : ℝ)⁻¹ := by
      rw [inv_one, Real.rpow_one]
      exact_mod_cast one_le_hypergraphSubrank_kronPow phiFive_nonempty 1
    exact h1.trans (le_csSup (asympHypergraphSubrank_bddAbove phiFive) hmem)
  have hasymp_pos : 0 < asympHypergraphSubrank phiFive := lt_of_lt_of_le zero_lt_one hasymp_ge1
  have hasymp_ge5 : 5 ≤ asympHypergraphSubrank phiFive := by
    unfold Real.logb at hlogb_ge
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_div_iff_of_pos_right hlog2_pos] at hlogb_ge
    exact (Real.log_le_log_iff (by norm_num) hasymp_pos).mp hlogb_ge
  -- Step 2: Upper bound `(tensorSubrank K (T^{⊠ m}))^{1/m} ≤ 5` for every `m ≥ 1`
  let seq : ℕ → ℝ := fun m =>
    (tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) : ℝ) ^ (m : ℝ)⁻¹
  have hseq_le5 : ∀ m : ℕ, 1 ≤ m → seq m ≤ 5 := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hsub_le : tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) ≤ 5 ^ m := by
      have hcard := tensorSubrank_le_card_leg0 K (tensorKronPow K (fourAPTensorFive K) m)
      simpa [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card] using hcard
    have hreal_le : (tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) : ℝ) ≤ (5 : ℝ) ^ m := by
      exact_mod_cast hsub_le
    calc seq m
        ≤ ((5 : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hreal_le (inv_nonneg.mpr (le_of_lt hm_pos))
      _ = ((5 : ℝ) ^ (m : ℝ)) ^ (m : ℝ)⁻¹ := by rw [Real.rpow_natCast]
      _ = 5 := by rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm_ne, Real.rpow_one]
  -- Step 3: Squeeze `seq m → 5` as `m → ∞`
  let lbSeq : ℕ → ℝ := fun m =>
    ((hypergraphSubrank (hypergraphKronPow phiFive m) : ℝ) ^ (m : ℝ)⁻¹) /
      ((((4 * m + 1 : ℕ) ^ 4 : ℝ)) ^ (m : ℝ)⁻¹)
  have hlb_tend : Filter.Tendsto lbSeq Filter.atTop (nhds (asympHypergraphSubrank phiFive)) := by
    have hdiv := (hypergraphSubrank_tendsto_asympHypergraphSubrank phiFive phiFive_nonempty).div
      tendsto_degFactor_rpow_one one_ne_zero
    rwa [div_one] at hdiv
  have hlb_le_seq : ∀ m : ℕ, 1 ≤ m → lbSeq m ≤ seq m := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdeg_base_pos : (0 : ℝ) < (((4 * m + 1 : ℕ) ^ 4 : ℝ)) := by
      have hp : (0 : ℕ) < (4 * m + 1) ^ 4 := by positivity
      exact_mod_cast hp
    have hdeg_pos : 0 < ((((4 * m + 1 : ℕ) ^ 4 : ℝ)) ^ (m : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos hdeg_base_pos _
    dsimp [lbSeq, seq]
    rw [div_le_iff₀ hdeg_pos,
        ← Real.mul_rpow (Nat.cast_nonneg _) (le_of_lt hdeg_base_pos), mul_comm]
    have hlift_nat := hypergraphSubrank_le_degFactor_mul_tensorSubrank K hm
    have hlift_real :
        (hypergraphSubrank (hypergraphKronPow phiFive m) : ℝ) ≤
          (((4 * m + 1 : ℕ) ^ 4 : ℝ)) *
            (tensorSubrank K (tensorKronPow K (fourAPTensorFive K) m) : ℝ) := by
      exact_mod_cast hlift_nat
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hlift_real (inv_nonneg.mpr (le_of_lt hm_pos))
  have hasymp_le5 : asympHypergraphSubrank phiFive ≤ 5 := by
    refine le_of_tendsto hlb_tend ?_
    exact (Filter.eventually_ge_atTop 1).mono fun m hm => (hlb_le_seq m hm).trans (hseq_le5 m hm)
  have hasymp_eq5 : asympHypergraphSubrank phiFive = 5 := le_antisymm hasymp_le5 hasymp_ge5
  rw [hasymp_eq5] at hlb_tend
  have htend_seq : Filter.Tendsto seq Filter.atTop (nhds (5 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds
      ((Filter.eventually_ge_atTop 1).mono hlb_le_seq)
      ((Filter.eventually_ge_atTop 1).mono hseq_le5)
  -- Step 4: Deduce `sSup (seq '' Ici 1) = 5`
  have hbdd_seq : BddAbove (seq '' Set.Ici 1) := by
    refine ⟨5, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hseq_le5 m hm
  have hsup_le5 : sSup (seq '' Set.Ici 1) ≤ 5 := by
    refine csSup_le ⟨seq 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hseq_le5 m hm
  have h5_le_sup : 5 ≤ sSup (seq '' Set.Ici 1) := by
    refine le_of_tendsto htend_seq ?_
    exact (Filter.eventually_ge_atTop 1).mono fun m hm => le_csSup hbdd_seq ⟨m, hm, rfl⟩
  exact ⟨htend_seq, le_antisymm hsup_le5 h5_le_sup⟩

end VandermondeAndLift

end FourAP
