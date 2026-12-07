import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# C02 — Prime Sum–Difference Dichotomy at `11/6` for General 4-AP Laws on `𝔽_p^n`

Formalizes Claim `C02` (`claims/C02-prime-sd-dichotomy.md`):
1. Discrete Shannon entropy `ent p X` for random variables on finite probability spaces.
2. General abelian-group sum–difference inequality (Tao & Vu, *Deleted Scenes*, Prop. 3.6;
   Lau & Nair, `arXiv:2312.11017`, Theorem 5 & Corollary 3):
   `5 * H(U, V) + H(U - V) ≤ 4 * H(U) + 4 * H(V) + 3 * H(U + V)` and hence
   `6 * H(U - V) ≤ 4 * H(U) + 4 * H(V) + 3 * H(U + V)` on every `[AddCommGroup G]`.
3. Harmonic prime upper bounds (`p = 5` and `p = 7`): for any `ZMod 5`-module or `ZMod 7`-module
   (in particular `Fin n → ZMod 5` and `Fin n → ZMod 7` for all `n`),
   `6 * H(X + 3 • D) ≤ 11 * max (H(X)) (max (H(X + D)) (H(X + 2 • D)))`.
4. Non-harmonic prime strict lower bound (`p ≥ 11`, all `n ≥ 1`): explicit 7-point hexagonal-shell
   distribution with exact equal source entropies `H(X) = H(X + D) = H(X + 2 • D) > 0` satisfying
   `11 * H(X) < 6 * H(X + 3 • D)` via `(3 : ℝ) ^ 108 < (5 : ℝ) ^ 55 * (2 : ℝ) ^ 44`.
-/

namespace FourAP

open scoped BigOperators

noncomputable section

/-! ## Section 1: Finite Discrete Shannon Entropy & Information Inequalities -/

section Entropy

/-- Finite probability mass assignment on a `Fintype` sample space `Ω`. -/
structure IsProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop where
  nonneg : ∀ ω : Ω, 0 ≤ p ω
  sum_eq_one : ∑ ω : Ω, p ω = 1

/-- Pushforward point mass of `X : Ω → α` at `a : α` under weights `p : Ω → ℝ`. -/
def massOf {Ω α : Type*} [Fintype Ω] [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), p ω

/-- Discrete Shannon entropy (in nats) of `X : Ω → α` under weights `p : Ω → ℝ`. -/
def ent {Ω α : Type*} [Fintype Ω] [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image X, Real.negMulLog (massOf p X a)

lemma massOf_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) :
    0 ≤ massOf p X a :=
  Finset.sum_nonneg (fun ω _ => hp ω)

lemma massOf_eq_zero_of_not_mem_image {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) {a : α} (ha : a ∉ Finset.univ.image X) :
    massOf p X a = 0 := by
  unfold massOf
  refine Finset.sum_eq_zero (fun ω hω => ?_)
  rw [Finset.mem_filter] at hω
  exact (ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hω.2⟩)).elim

lemma ent_eq_sum_superset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) {S : Finset α} (hS : Finset.univ.image X ⊆ S) :
    ent p X = ∑ a ∈ S, Real.negMulLog (massOf p X a) := by
  unfold ent
  refine Finset.sum_subset hS (fun a _ ha => ?_)
  rw [massOf_eq_zero_of_not_mem_image p X ha, Real.negMulLog_zero]

lemma ent_eq_sum_univ {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) :
    ent p X = ∑ a : α, Real.negMulLog (massOf p X a) :=
  ent_eq_sum_superset p X (Finset.subset_univ _)

@[simp]
lemma massOf_id {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (ω : Ω) :
    massOf p id ω = p ω := by
  unfold massOf
  have hfilt : Finset.univ.filter (fun x : Ω => id x = ω) = {ω} := by
    ext x
    simp
  rw [hfilt, Finset.sum_singleton]

lemma ent_id_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) :
    ent p id = ∑ ω : Ω, Real.negMulLog (p ω) := by
  rw [ent_eq_sum_univ]
  refine Finset.sum_congr rfl (fun ω _ => by rw [massOf_id])

lemma sum_massOf_superset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (X : Ω → α) {S : Finset α} (hS : Finset.univ.image X ⊆ S) :
    (∑ a ∈ S, massOf p X a) = ∑ ω : Ω, p ω := by
  unfold massOf
  have hmaps : (((Finset.univ : Finset Ω) : Set Ω)).MapsTo X S := fun ω _ =>
    hS (Finset.mem_image_of_mem X (Finset.mem_univ ω))
  exact Finset.sum_fiberwise_of_maps_to hmaps p

lemma massOf_le_one {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (a : α) :
    massOf p X a ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ => hp.nonneg ω)

lemma ent_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) :
    0 ≤ ent p X :=
  Finset.sum_nonneg (fun a _ =>
    Real.negMulLog_nonneg (massOf_nonneg hp.nonneg X a) (massOf_le_one hp X a))

@[simp]
lemma ent_const {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {p : Ω → ℝ} (hp : IsProb p) (c : α) :
    ent p (fun _ : Ω => c) = 0 := by
  rw [ent_eq_sum_superset p (fun _ => c) (S := {c}) (by intro x hx; simp at hx; simp [hx])]
  rw [Finset.sum_singleton]
  have hm : massOf p (fun _ : Ω => c) c = 1 := by
    unfold massOf
    simp [hp.sum_eq_one]
  rw [hm, Real.negMulLog_one]

lemma ent_eq_of_massOf_eq {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α]
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} {X₁ : Ω₁ → α} {X₂ : Ω₂ → α}
    (h : ∀ a : α, massOf p₁ X₁ a = massOf p₂ X₂ a) :
    ent p₁ X₁ = ent p₂ X₂ := by
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [ent_eq_sum_superset p₁ X₁ Finset.subset_union_left,
      ent_eq_sum_superset p₂ X₂ Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun a _ => by rw [h a])

lemma massOf_comp {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (g : α → β) (b : β)
    {S : Finset α} (hS : Finset.univ.image X ⊆ S) :
    massOf p (fun ω => g (X ω)) b =
      ∑ a ∈ S.filter (fun a => g a = b), massOf p X a := by
  unfold massOf
  have hmaps : ((Finset.univ.filter (fun ω : Ω => g (X ω) = b) : Finset Ω) : Set Ω).MapsTo
      X (S.filter (fun a => g a = b)) := by
    intro ω hω
    simp only [Finset.mem_coe, Finset.mem_filter] at hω ⊢
    exact ⟨hS (Finset.mem_image_of_mem X hω.1), hω.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_filter] at ha
  have hfilt : (Finset.univ.filter (fun ω : Ω => g (X ω) = b)).filter (fun ω => X ω = a) =
      Finset.univ.filter (fun ω : Ω => X ω = a) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, ha.2], h⟩⟩
  rw [hfilt]

lemma massOf_comp_eq_of_massOf_eq {Ω₁ Ω₂ α β : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq α] [DecidableEq β]
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} {X₁ : Ω₁ → α} {X₂ : Ω₂ → α}
    (h : ∀ a : α, massOf p₁ X₁ a = massOf p₂ X₂ a) (g : α → β) (b : β) :
    massOf p₁ (fun ω => g (X₁ ω)) b = massOf p₂ (fun ω => g (X₂ ω)) b := by
  let S : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [massOf_comp p₁ X₁ g b Finset.subset_union_left,
      massOf_comp p₂ X₂ g b Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun a _ => h a)

private lemma massOf_filter_ne_zero {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    (p : Ω → ℝ) (Y : Ω → γ) (y : γ) :
    massOf p Y y = ∑ ω ∈ (Finset.univ.filter (fun ω => p ω ≠ 0)).filter (fun ω => Y ω = y), p ω := by
  unfold massOf
  symm
  refine Finset.sum_subset ?_ (fun ω hω hnot => ?_)
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω hnot
    by_contra hp0
    exact hnot ⟨hp0, hω⟩

private lemma ent_eq_sum_image_filter_ne_zero {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    (p : Ω → ℝ) (Y : Ω → γ) :
    ent p Y =
      ∑ y ∈ (Finset.univ.filter (fun ω => p ω ≠ 0)).image Y, Real.negMulLog (massOf p Y y) := by
  unfold ent
  symm
  refine Finset.sum_subset (Finset.image_subset_image (Finset.subset_univ _)) (fun y _ hny => ?_)
  have hm0 : massOf p Y y = 0 := by
    rw [massOf_filter_ne_zero p Y y]
    refine Finset.sum_eq_zero (fun ω hω => ?_)
    rw [Finset.mem_filter] at hω
    exact (hny (Finset.mem_image.mpr ⟨ω, hω.1, hω.2⟩)).elim
  rw [hm0, Real.negMulLog_zero]

private lemma massOf_congr_of_ne_zero {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (p : Ω → ℝ) (F₁ F₂ : Ω → α) (hF : ∀ ω, p ω ≠ 0 → F₁ ω = F₂ ω) (a : α) :
    massOf p F₁ a = massOf p F₂ a := by
  rw [massOf_filter_ne_zero p F₁ a, massOf_filter_ne_zero p F₂ a]
  have hfilt :
      (Finset.univ.filter (fun ω => p ω ≠ 0)).filter (fun ω => F₁ ω = a) =
        (Finset.univ.filter (fun ω => p ω ≠ 0)).filter (fun ω => F₂ ω = a) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp0, ha1⟩ => ⟨hp0, (hF ω hp0).symm.trans ha1⟩,
           fun ⟨hp0, ha2⟩ => ⟨hp0, (hF ω hp0).trans ha2⟩⟩
  rw [hfilt]

/-- Entropy invariance under maps that are injective on the positive-mass support of `X`. -/
lemma ent_comp_injOn_support {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (f : α → β)
    (hinj : ∀ ω₁ ω₂ : Ω, p ω₁ ≠ 0 → p ω₂ ≠ 0 → f (X ω₁) = f (X ω₂) → X ω₁ = X ω₂) :
    ent p (fun ω => f (X ω)) = ent p X := by
  let Ωpos : Finset Ω := Finset.univ.filter (fun ω => p ω ≠ 0)
  let Spos : Finset α := Ωpos.image X
  rw [ent_eq_sum_image_filter_ne_zero p (fun ω => f (X ω)),
      ent_eq_sum_image_filter_ne_zero p X]
  change (∑ y ∈ Ωpos.image (fun ω => f (X ω)), Real.negMulLog (massOf p (fun ω => f (X ω)) y)) =
    ∑ a ∈ Spos, Real.negMulLog (massOf p X a)
  have hT_eq : Ωpos.image (fun ω => f (X ω)) = Spos.image f := (Finset.image_image).symm
  rw [hT_eq]
  have hinj_S : Set.InjOn f Spos := by
    intro a₁ ha₁ a₂ ha₂ hfa
    rcases Finset.mem_image.mp ha₁ with ⟨ω₁, hω₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨ω₂, hω₂, rfl⟩
    rw [Finset.mem_filter] at hω₁ hω₂
    exact hinj ω₁ ω₂ hω₁.2 hω₂.2 hfa
  rw [Finset.sum_image hinj_S]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rcases Finset.mem_image.mp ha with ⟨ω₀, hω₀, rfl⟩
  rw [Finset.mem_filter] at hω₀
  congr 1
  rw [massOf_filter_ne_zero p (fun ω => f (X ω)) (f (X ω₀)),
      massOf_filter_ne_zero p X (X ω₀)]
  have hfilt : Ωpos.filter (fun ω => f (X ω) = f (X ω₀)) =
      Ωpos.filter (fun ω => X ω = X ω₀) := by
    ext ω
    simp only [Ωpos, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.1, hinj ω ω₀ h.1 hω₀.2 h.2⟩, fun h => ⟨h.1, by rw [h.2]⟩⟩
  exact congrArg (fun s => ∑ ω ∈ s, p ω) hfilt

lemma ent_comp_injective {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    ent p (fun ω => f (X ω)) = ent p X :=
  ent_comp_injOn_support p X f (fun _ _ _ _ h => hf h)

lemma massOf_pair_sum_snd {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α)
    {T : Finset β} (hT : Finset.univ.image Y ⊆ T) :
    (∑ b ∈ T, massOf p (fun ω => (X ω, Y ω)) (a, b)) = massOf p X a := by
  have hcomp := massOf_comp p (fun ω => (X ω, Y ω)) Prod.fst a
    (S := {a} ×ˢ T ∪ Finset.univ.image (fun ω => (X ω, Y ω))) Finset.subset_union_right
  unfold massOf at *
  have hmaps : ((Finset.univ.filter (fun ω : Ω => X ω = a) : Finset Ω) : Set Ω).MapsTo
      Y T := fun ω hω => hT (Finset.mem_image_of_mem Y (Finset.mem_univ ω))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps p]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hfilt : Finset.univ.filter (fun ω : Ω => (X ω, Y ω) = (a, b)) =
      (Finset.univ.filter (fun ω : Ω => X ω = a)).filter (fun ω => Y ω = b) := by
    ext ω
    simp [Prod.ext_iff]
  rw [hfilt]

/-- Exact representation of conditional entropy `H(W, D) - H(W)` over finite supports. -/
private lemma ent_pair_sub_ent_eq {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (W : Ω → α) (D : Ω → β)
    {SW : Finset α} (hSW : Finset.univ.image W ⊆ SW)
    {SD : Finset β} (hSD : Finset.univ.image D ⊆ SD) :
    ent p (fun ω => (W ω, D ω)) - ent p W =
      ∑ w ∈ SW, ∑ d ∈ SD,
        (-massOf p (fun ω => (W ω, D ω)) (w, d) *
          Real.log (massOf p (fun ω => (W ω, D ω)) (w, d) / massOf p W w)) := by
  have hS_prod : Finset.univ.image (fun ω => (W ω, D ω)) ⊆ SW ×ˢ SD := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ω, hω, rfl⟩
    exact Finset.mem_product.mpr ⟨hSW (Finset.mem_image_of_mem W hω),
      hSD (Finset.mem_image_of_mem D hω)⟩
  rw [ent_eq_sum_superset p (fun ω => (W ω, D ω)) hS_prod,
      ent_eq_sum_superset p W hSW, Finset.sum_product, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  let P : β → ℝ := fun d => massOf p (fun ω => (W ω, D ω)) (w, d)
  let PW : ℝ := massOf p W w
  change (∑ d ∈ SD, Real.negMulLog (P d)) - Real.negMulLog PW =
    ∑ d ∈ SD, (-P d * Real.log (P d / PW))
  have hP_nonneg : ∀ d, 0 ≤ P d := fun d => massOf_nonneg hp _ _
  have hPW_eq : (∑ d ∈ SD, P d) = PW := massOf_pair_sum_snd p W D w hSD
  have hPW_nonneg : 0 ≤ PW := massOf_nonneg hp W w
  rcases eq_or_lt_of_le hPW_nonneg with hPW0 | hPW_pos
  · have hPW_z : PW = 0 := hPW0.symm
    have hsum0 : ∑ d ∈ SD, P d = 0 := hPW_eq.trans hPW_z
    have hall0 : ∀ d ∈ SD, P d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hP_nonneg d)).mp hsum0
    rw [hPW_z, Real.negMulLog_zero, sub_zero]
    rw [Finset.sum_eq_zero (fun d hd => by rw [hall0 d hd, Real.negMulLog_zero]),
        Finset.sum_eq_zero (fun d hd => by simp [hall0 d hd])]
  · have hPW_ne : PW ≠ 0 := ne_of_gt hPW_pos
    have hsplit : Real.negMulLog PW = ∑ d ∈ SD, (P d / PW) * Real.negMulLog PW := by
      rw [← Finset.sum_mul]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hPW_eq, mul_inv_cancel₀ hPW_ne, one_mul]
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rcases eq_or_lt_of_le (hP_nonneg d) with hPd0 | hPd_pos
    · simp [← hPd0]
    · have hPd_ne : P d ≠ 0 := ne_of_gt hPd_pos
      simp only [Real.negMulLog]
      rw [Real.log_div hPd_ne hPW_ne]
      have hcancel : (P d / PW) * (-PW * Real.log PW) = -P d * Real.log PW := by
        field_simp [hPW_ne]
      rw [hcancel]
      ring

/-- **Conditional data-processing / strong subadditivity**:
`H(W, D) - H(W) ≤ H(g(W), D) - H(g(W))`. -/
theorem ent_cond_comp_le {Ω α β γ : Type*} [Fintype Ω]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {p : Ω → ℝ} (hp : IsProb p) (W : Ω → α) (D : Ω → β) (g : α → γ) :
    ent p (fun ω => (W ω, D ω)) - ent p W ≤
      ent p (fun ω => (g (W ω), D ω)) - ent p (fun ω => g (W ω)) := by
  let SW : Finset α := Finset.univ.image W
  let SD : Finset β := Finset.univ.image D
  let SZ : Finset γ := SW.image g
  have hSZ : Finset.univ.image (fun ω => g (W ω)) ⊆ SZ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
    exact Finset.mem_image_of_mem g (Finset.mem_image_of_mem W hω)
  rw [ent_pair_sub_ent_eq hp.nonneg W D (Finset.Subset.refl SW) (Finset.Subset.refl SD),
      ent_pair_sub_ent_eq hp.nonneg (fun ω => g (W ω)) D hSZ (Finset.Subset.refl SD)]
  let P : α → β → ℝ := fun w d => massOf p (fun ω => (W ω, D ω)) (w, d)
  let PW : α → ℝ := fun w => massOf p W w
  let Q : γ → β → ℝ := fun z d => massOf p (fun ω => (g (W ω), D ω)) (z, d)
  let QZ : γ → ℝ := fun z => massOf p (fun ω => g (W ω)) z
  have hQ_fiber : ∀ z ∈ SZ, ∀ d ∈ SD,
      Q z d = ∑ w ∈ SW.filter (fun w => g w = z), P w d := by
    intro z _ d hd
    have hprod : Finset.univ.image (fun ω => (W ω, D ω)) ⊆ SW ×ˢ SD := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨ω, hω, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem W hω, Finset.mem_image_of_mem D hω⟩
    have hc := massOf_comp p (fun ω => (W ω, D ω)) (fun q : α × β => (g q.1, q.2)) (z, d) hprod
    change Q z d = _ at hc
    rw [hc]
    refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff] at hq ⊢
      exact ⟨hq.1.1, hq.2.1⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff] at hq₁ hq₂
      exact Prod.ext heq (hq₁.2.2.trans hq₂.2.2.symm)
    · intro w hw
      rw [Finset.mem_filter] at hw
      exact ⟨(w, d),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw.1, hd⟩, Prod.ext hw.2 rfl⟩, rfl⟩
    · intro q hq
      simp only [Finset.mem_filter, Prod.ext_iff] at hq
      change massOf p (fun ω => (W ω, D ω)) (q.1, q.2) = P q.1 d
      rw [hq.2.2]
  have hRHS_rewrite :
      (∑ z ∈ SZ, ∑ d ∈ SD, (-Q z d * Real.log (Q z d / QZ z))) =
        ∑ w ∈ SW, ∑ d ∈ SD, (-P w d * Real.log (Q (g w) d / QZ (g w))) := by
    have hstep1 :
        (∑ z ∈ SZ, ∑ d ∈ SD, (-Q z d * Real.log (Q z d / QZ z))) =
          ∑ z ∈ SZ, ∑ w ∈ SW.filter (fun w => g w = z),
            ∑ d ∈ SD, (-P w d * Real.log (Q (g w) d / QZ (g w))) := by
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      nth_rewrite 1 [hQ_fiber z hz d hd]
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [Finset.mem_filter] at hw
      rw [← hw.2]
    rw [hstep1]
    have hmaps : (SW : Set α).MapsTo g SZ := fun w hw => Finset.mem_image_of_mem g hw
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  change (∑ w ∈ SW, ∑ d ∈ SD, (-P w d * Real.log (P w d / PW w))) ≤ _
  rw [hRHS_rewrite]
  refine Finset.sum_le_sum (fun w hw => ?_)
  have hP_nonneg : ∀ d, 0 ≤ P w d := fun d => massOf_nonneg hp.nonneg _ _
  have hPW_eq : (∑ d ∈ SD, P w d) = PW w := massOf_pair_sum_snd p W D w (Finset.Subset.refl SD)
  have hPW_nonneg : 0 ≤ PW w := massOf_nonneg hp.nonneg W w
  rcases eq_or_lt_of_le hPW_nonneg with hPW0 | hPW_pos
  · have hall0 : ∀ d ∈ SD, P w d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hP_nonneg d)).mp (hPW_eq.trans hPW0.symm)
    rw [Finset.sum_eq_zero (fun d hd => by rw [hall0 d hd]; ring),
        Finset.sum_eq_zero (fun d hd => by rw [hall0 d hd]; ring)]
  · have hPW_ne : PW w ≠ 0 := ne_of_gt hPW_pos
    have hQZ_eq : QZ (g w) = ∑ w' ∈ SW.filter (fun w' => g w' = g w), PW w' :=
      massOf_comp p W g (g w) (Finset.Subset.refl SW)
    have hQZ_ge : PW w ≤ QZ (g w) := by
      rw [hQZ_eq]
      exact Finset.single_le_sum (fun w' _ => massOf_nonneg hp.nonneg W w')
        (Finset.mem_filter.mpr ⟨hw, rfl⟩)
    have hQZ_pos : 0 < QZ (g w) := lt_of_lt_of_le hPW_pos hQZ_ge
    have hQZ_ne : QZ (g w) ≠ 0 := ne_of_gt hQZ_pos
    have hQ_sum : (∑ d ∈ SD, Q (g w) d) = QZ (g w) :=
      massOf_pair_sum_snd p (fun ω => g (W ω)) D (g w) (Finset.Subset.refl SD)
    have hterm : ∀ d ∈ SD,
        (-P w d * Real.log (P w d / PW w)) -
          (-P w d * Real.log (Q (g w) d / QZ (g w))) ≤
          PW w * (Q (g w) d / QZ (g w)) - P w d := by
      intro d hd
      rcases eq_or_lt_of_le (hP_nonneg d) with hPd0 | hPd_pos
      · simp only [← hPd0, neg_zero, zero_mul, sub_zero]
        exact mul_nonneg hPW_nonneg (div_nonneg (massOf_nonneg hp.nonneg _ _) (le_of_lt hQZ_pos))
      · have hQ_ge : P w d ≤ Q (g w) d := by
          rw [hQ_fiber (g w) (Finset.mem_image_of_mem g hw) d hd]
          exact Finset.single_le_sum (fun w' _ => massOf_nonneg hp.nonneg _ _)
            (Finset.mem_filter.mpr ⟨hw, rfl⟩)
        have hQ_pos : 0 < Q (g w) d := lt_of_lt_of_le hPd_pos hQ_ge
        let a : ℝ := P w d / PW w
        let b : ℝ := Q (g w) d / QZ (g w)
        have ha_pos : 0 < a := div_pos hPd_pos hPW_pos
        have hb_pos : 0 < b := div_pos hQ_pos hQZ_pos
        have hlog_ineq : Real.log (b / a) ≤ b / a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
        have hdiff_eq :
            (-P w d * Real.log a) - (-P w d * Real.log b) = P w d * Real.log (b / a) := by
          rw [Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)]
          ring
        have hrhs_eq : P w d * (b / a - 1) = PW w * b - P w d := by
          have ha_def : a = P w d / PW w := rfl
          have hPd_ne : P w d ≠ 0 := ne_of_gt hPd_pos
          rw [ha_def]
          field_simp [hPW_ne, hPd_ne]
        have hm := mul_le_mul_of_nonneg_left hlog_ineq (le_of_lt hPd_pos)
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    have hdiv_sum : (∑ d ∈ SD, Q (g w) d / QZ (g w)) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, hQ_sum, mul_inv_cancel₀ hQZ_ne]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hdiv_sum, mul_one, hPW_eq, sub_self] at hsum_le
    linarith

attribute [irreducible] ent

/-- Subadditivity of discrete Shannon entropy: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem ent_pair_le {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (Y : Ω → β) :
    ent p (fun ω => (X ω, Y ω)) ≤ ent p X + ent p Y := by
  have hcond := ent_cond_comp_le hp X Y (fun _ : α => ())
  have hunit : ent p (fun _ : Ω => ()) = 0 := ent_const hp ()
  have hinj : Function.Injective (fun y : β => ((), y)) := fun _ _ h => (Prod.ext_iff.mp h).2
  have hpair : ent p (fun ω => ((), Y ω)) = ent p Y := ent_comp_injective p Y hinj
  linarith

/-- Nonnegativity of conditional entropy: `H(X) ≤ H(X, Y)`. -/
theorem ent_le_ent_pair_left {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (Y : Ω → β) :
    ent p X ≤ ent p (fun ω => (X ω, Y ω)) := by
  have hid := ent_pair_sub_ent_eq hp.nonneg X Y
    (Finset.Subset.refl (Finset.univ.image X)) (Finset.Subset.refl (Finset.univ.image Y))
  have hnonneg : 0 ≤ ∑ w ∈ Finset.univ.image X, ∑ d ∈ Finset.univ.image Y,
      (-massOf p (fun ω => (X ω, Y ω)) (w, d) *
        Real.log (massOf p (fun ω => (X ω, Y ω)) (w, d) / massOf p X w)) := by
    refine Finset.sum_nonneg (fun w _ => Finset.sum_nonneg (fun d hd => ?_))
    let Pwd := massOf p (fun ω => (X ω, Y ω)) (w, d)
    let PWw := massOf p X w
    change 0 ≤ -Pwd * Real.log (Pwd / PWw)
    rcases eq_or_lt_of_le (massOf_nonneg hp.nonneg (fun ω => (X ω, Y ω)) (w, d)) with h0 | hpos
    · have hz : Pwd = 0 := h0.symm
      rw [hz]
      ring_nf
      exact le_rfl
    · have hle : Pwd ≤ PWw := by
        change Pwd ≤ massOf p X w
        rw [← massOf_pair_sum_snd p X Y w (Finset.Subset.refl (Finset.univ.image Y))]
        exact Finset.single_le_sum (fun d' _ => massOf_nonneg hp.nonneg _ _) hd
      have hPW_pos : 0 < PWw := lt_of_lt_of_le hpos hle
      have hdiv_le : Pwd / PWw ≤ 1 := (div_le_one hPW_pos).mpr hle
      have hlog_nonpos : Real.log (Pwd / PWw) ≤ 0 :=
        Real.log_nonpos (div_nonneg (le_of_lt hpos) (le_of_lt hPW_pos)) hdiv_le
      have hprod : 0 ≤ Pwd * (-Real.log (Pwd / PWw)) :=
        mul_nonneg (le_of_lt hpos) (neg_nonneg.mpr hlog_nonpos)
      linarith
  rw [← hid] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Data processing for deterministic functions: `H(g(X)) ≤ H(X)`. -/
theorem ent_comp_le {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {p : Ω → ℝ} (hp : IsProb p) (X : Ω → α) (g : α → β) :
    ent p (fun ω => g (X ω)) ≤ ent p X := by
  have h1 : ent p (fun ω => g (X ω)) ≤ ent p (fun ω => (g (X ω), X ω)) :=
    ent_le_ent_pair_left hp (fun ω => g (X ω)) X
  have hinj : Function.Injective (fun a : α => (g a, a)) := fun _ _ h => (Prod.ext_iff.mp h).2
  have h2 : ent p (fun ω => (g (X ω), X ω)) = ent p X := ent_comp_injective p X hinj
  exact le_of_le_of_eq h1 h2

end Entropy

/-! ## Section 2: Conditionally Independent Fiber Product & Tao–Vu / Lau–Nair Bound -/

section AbelianGroupBound

/-- Conditionally independent coupling of `(Ω₁, p₁)` and `(Ω₂, p₂)` over a common marginal `γ`. -/
def fiberProd {Ω₁ Ω₂ γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
    (p₁ : Ω₁ → ℝ) (Z₁ : Ω₁ → γ) (p₂ : Ω₂ → ℝ) (Z₂ : Ω₂ → γ) : Ω₁ × Ω₂ → ℝ :=
  fun q => if Z₁ q.1 = Z₂ q.2 then p₁ q.1 * p₂ q.2 / massOf p₁ Z₁ (Z₁ q.1) else 0

section FiberProdLemmas

variable {Ω₁ Ω₂ γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
variable {p₁ : Ω₁ → ℝ} {Z₁ : Ω₁ → γ} {p₂ : Ω₂ → ℝ} {Z₂ : Ω₂ → γ}

lemma fiberProd_nonneg (hp₁ : IsProb p₁) (hp₂ : IsProb p₂) (q : Ω₁ × Ω₂) :
    0 ≤ fiberProd p₁ Z₁ p₂ Z₂ q := by
  unfold fiberProd
  split_ifs
  · exact div_nonneg (mul_nonneg (hp₁.nonneg q.1) (hp₂.nonneg q.2))
      (massOf_nonneg hp₁.nonneg Z₁ (Z₁ q.1))
  · exact le_rfl

lemma fiberProd_eq_of_ne_zero {q : Ω₁ × Ω₂} (hq : fiberProd p₁ Z₁ p₂ Z₂ q ≠ 0) :
    Z₁ q.1 = Z₂ q.2 ∧ p₁ q.1 ≠ 0 ∧ p₂ q.2 ≠ 0 := by
  unfold fiberProd at hq
  split_ifs at hq with heq
  · refine ⟨heq, ?_, ?_⟩
    · intro h1; simp [h1] at hq
    · intro h2; simp [h2] at hq
  · exact (hq rfl).elim

lemma fiberProd_sum_snd (hp₁ : IsProb p₁)
    (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z) (ω₁ : Ω₁) :
    (∑ ω₂ : Ω₂, fiberProd p₁ Z₁ p₂ Z₂ (ω₁, ω₂)) = p₁ ω₁ := by
  rcases eq_or_lt_of_le (hp₁.nonneg ω₁) with h0 | hpos
  · rw [← h0]
    refine Finset.sum_eq_zero (fun ω₂ _ => ?_)
    simp [fiberProd, ← h0]
  · have hM_ge : p₁ ω₁ ≤ massOf p₁ Z₁ (Z₁ ω₁) := by
      unfold massOf
      exact Finset.single_le_sum (fun x _ => hp₁.nonneg x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, rfl⟩)
    have hM_ne : massOf p₁ Z₁ (Z₁ ω₁) ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos hM_ge)
    have hsum_eq :
        (∑ ω₂ : Ω₂, fiberProd p₁ Z₁ p₂ Z₂ (ω₁, ω₂)) =
          (p₁ ω₁ / massOf p₁ Z₁ (Z₁ ω₁)) * massOf p₂ Z₂ (Z₁ ω₁) := by
      nth_rewrite 2 [massOf]
      unfold fiberProd
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ω₂ _ => ?_)
      by_cases h : Z₁ ω₁ = Z₂ ω₂
      · have h' : Z₂ ω₂ = Z₁ ω₁ := h.symm
        simp only [ite_eq_left h, ite_eq_left h']
        ring
      · have h' : ¬ Z₂ ω₂ = Z₁ ω₁ := fun e => h e.symm
        simp only [ite_eq_right h, ite_eq_right h']
    rw [hsum_eq, ← hmarg (Z₁ ω₁), div_mul_cancel₀ _ hM_ne]

lemma fiberProd_sum_fst (_hp₁ : IsProb p₁) (hp₂ : IsProb p₂)
    (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z) (ω₂ : Ω₂) :
    (∑ ω₁ : Ω₁, fiberProd p₁ Z₁ p₂ Z₂ (ω₁, ω₂)) = p₂ ω₂ := by
  rcases eq_or_lt_of_le (hp₂.nonneg ω₂) with h0 | hpos
  · rw [← h0]
    refine Finset.sum_eq_zero (fun ω₁ _ => ?_)
    simp [fiberProd, ← h0]
  · have hM2_ge : p₂ ω₂ ≤ massOf p₂ Z₂ (Z₂ ω₂) := by
      unfold massOf
      exact Finset.single_le_sum (fun y _ => hp₂.nonneg y)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₂, rfl⟩)
    have hM_eq : massOf p₁ Z₁ (Z₂ ω₂) = massOf p₂ Z₂ (Z₂ ω₂) := hmarg (Z₂ ω₂)
    have hM_ne : massOf p₁ Z₁ (Z₂ ω₂) ≠ 0 := by
      rw [hM_eq]; exact ne_of_gt (lt_of_lt_of_le hpos hM2_ge)
    have hsum_eq :
        (∑ ω₁ : Ω₁, fiberProd p₁ Z₁ p₂ Z₂ (ω₁, ω₂)) =
          (p₂ ω₂ / massOf p₁ Z₁ (Z₂ ω₂)) * massOf p₁ Z₁ (Z₂ ω₂) := by
      nth_rewrite 2 [massOf]
      unfold fiberProd
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ω₁ _ => ?_)
      by_cases h : Z₁ ω₁ = Z₂ ω₂
      · simp only [ite_eq_left h]
        rw [h]
        ring
      · simp only [ite_eq_right h]
    rw [hsum_eq, div_mul_cancel₀ _ hM_ne]

lemma fiberProd_isProb (hp₁ : IsProb p₁) (hp₂ : IsProb p₂)
    (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z) :
    IsProb (fiberProd p₁ Z₁ p₂ Z₂) where
  nonneg := fiberProd_nonneg hp₁ hp₂
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [fiberProd_sum_snd hp₁ hmarg]
    exact hp₁.sum_eq_one

lemma massOf_fiberProd_fst [DecidableEq Ω₁] {α : Type*} [DecidableEq α]
    (hp₁ : IsProb p₁) (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z)
    (X : Ω₁ → α) (a : α) :
    massOf (fiberProd p₁ Z₁ p₂ Z₂) (fun q => X q.1) a = massOf p₁ X a := by
  have hc := massOf_comp (fiberProd p₁ Z₁ p₂ Z₂) Prod.fst X a (Finset.subset_univ _)
  change massOf (fiberProd p₁ Z₁ p₂ Z₂) (fun q => X q.1) a = _ at hc
  rw [hc]
  unfold massOf
  refine Finset.sum_congr rfl (fun ω₁ _ => ?_)
  have hfilt : Finset.univ.filter (fun q : Ω₁ × Ω₂ => q.1 = ω₁) =
      ({ω₁} : Finset Ω₁) ×ˢ (Finset.univ : Finset Ω₂) := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_product, Finset.sum_singleton]
  exact fiberProd_sum_snd hp₁ hmarg ω₁

lemma massOf_fiberProd_snd [DecidableEq Ω₂] {β : Type*} [DecidableEq β]
    (hp₁ : IsProb p₁) (hp₂ : IsProb p₂) (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z)
    (Y : Ω₂ → β) (b : β) :
    massOf (fiberProd p₁ Z₁ p₂ Z₂) (fun q => Y q.2) b = massOf p₂ Y b := by
  have hc := massOf_comp (fiberProd p₁ Z₁ p₂ Z₂) Prod.snd Y b (Finset.subset_univ _)
  change massOf (fiberProd p₁ Z₁ p₂ Z₂) (fun q => Y q.2) b = _ at hc
  rw [hc]
  unfold massOf
  refine Finset.sum_congr rfl (fun ω₂ _ => ?_)
  have hfilt : Finset.univ.filter (fun q : Ω₁ × Ω₂ => q.2 = ω₂) =
      (Finset.univ : Finset Ω₁) ×ˢ ({ω₂} : Finset Ω₂) := by
    ext ⟨x, y⟩; simp [eq_comm]
  rw [hfilt, Finset.sum_product_right, Finset.sum_singleton]
  exact fiberProd_sum_fst hp₁ hp₂ hmarg ω₂

/-- Exact entropy identity for a conditionally independent fiber product:
`H(r) = H(p₁) + H(p₂) - H(Z₁)`. -/
lemma ent_id_fiberProd [DecidableEq Ω₁] [DecidableEq Ω₂] (hp₁ : IsProb p₁) (hp₂ : IsProb p₂)
    (hmarg : ∀ z : γ, massOf p₁ Z₁ z = massOf p₂ Z₂ z) :
    ent (fiberProd p₁ Z₁ p₂ Z₂) id = ent p₁ id + ent p₂ id - ent p₁ Z₁ := by
  let r := fiberProd p₁ Z₁ p₂ Z₂
  rw [ent_id_eq_sum r, ent_id_eq_sum p₁, ent_id_eq_sum p₂]
  have hpoint : ∀ q : Ω₁ × Ω₂,
      Real.negMulLog (r q) =
        (-r q * Real.log (p₁ q.1)) + (-r q * Real.log (p₂ q.2)) -
          (-r q * Real.log (massOf p₁ Z₁ (Z₁ q.1))) := by
    intro q
    by_cases hr0 : r q = 0
    · simp [hr0]
    · obtain ⟨heq, hp1_ne, hp2_ne⟩ := fiberProd_eq_of_ne_zero hr0
      have hM_ge : p₁ q.1 ≤ massOf p₁ Z₁ (Z₁ q.1) := by
        unfold massOf
        exact Finset.single_le_sum (fun x _ => hp₁.nonneg x)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, rfl⟩)
      have hp1_pos : 0 < p₁ q.1 := lt_of_le_of_ne (hp₁.nonneg q.1) (Ne.symm hp1_ne)
      have hM_ne : massOf p₁ Z₁ (Z₁ q.1) ≠ 0 := ne_of_gt (lt_of_lt_of_le hp1_pos hM_ge)
      have hr_eq : r q = p₁ q.1 * p₂ q.2 / massOf p₁ Z₁ (Z₁ q.1) := by
        simp [r, fiberProd, heq]
      simp only [Real.negMulLog]
      have hlog : Real.log (r q) =
          Real.log (p₁ q.1) + Real.log (p₂ q.2) - Real.log (massOf p₁ Z₁ (Z₁ q.1)) := by
        rw [hr_eq, Real.log_div (mul_ne_zero hp1_ne hp2_ne) hM_ne, Real.log_mul hp1_ne hp2_ne]
      rw [hlog]
      ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm1 : (∑ q : Ω₁ × Ω₂, (-r q * Real.log (p₁ q.1))) =
      ∑ ω₁ : Ω₁, Real.negMulLog (p₁ ω₁) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ω₁ _ => ?_)
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
    rw [fiberProd_sum_snd hp₁ hmarg ω₁]
  have hterm2 : (∑ q : Ω₁ × Ω₂, (-r q * Real.log (p₂ q.2))) =
      ∑ ω₂ : Ω₂, Real.negMulLog (p₂ ω₂) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun ω₂ _ => ?_)
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
    rw [fiberProd_sum_fst hp₁ hp₂ hmarg ω₂]
  have hterm3 : (∑ q : Ω₁ × Ω₂, (-r q * Real.log (massOf p₁ Z₁ (Z₁ q.1)))) = ent p₁ Z₁ := by
    unfold ent
    have hmaps : (((Finset.univ : Finset (Ω₁ × Ω₂)) : Set (Ω₁ × Ω₂))).MapsTo
        (fun q => Z₁ q.1) (Finset.univ.image Z₁) :=
      fun q _ => Finset.mem_image_of_mem Z₁ (Finset.mem_univ q.1)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hcongr :
        (∑ q ∈ Finset.univ.filter (fun q : Ω₁ × Ω₂ => Z₁ q.1 = z),
          (-r q * Real.log (massOf p₁ Z₁ (Z₁ q.1)))) =
        ∑ q ∈ Finset.univ.filter (fun q : Ω₁ × Ω₂ => Z₁ q.1 = z),
          (-r q * Real.log (massOf p₁ Z₁ z)) := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_filter] at hq
      rw [hq.2]
    rw [hcongr]
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
    have hm : (∑ q ∈ Finset.univ.filter (fun q : Ω₁ × Ω₂ => Z₁ q.1 = z), r q) =
        massOf p₁ Z₁ z := massOf_fiberProd_fst hp₁ hmarg Z₁ z
    rw [hm]
  rw [hterm1, hterm2, hterm3]

end FiberProdLemmas

private abbrev Ω₀T {G : Type*} (IU IV : Finset G) := ↥IU × ↥IV
private abbrev Ω₁T {G : Type*} (IU IV : Finset G) := Ω₀T IU IV × Ω₀T IU IV
private abbrev Ω₂T {G : Type*} (IU IV : Finset G) := Ω₁T IU IV × Ω₁T IU IV
private abbrev Ω₃T {G : Type*} (IU IV : Finset G) := Ω₂T IU IV × Ω₁T IU IV

set_option synthInstance.maxSize 512 in
/-- **Tao–Vu (Prop. 3.6) / Lau–Nair (`arXiv:2312.11017`, Theorem 5) sum–difference inequality**
on any abelian group `G`:
`5 * H(U, V) + H(U - V) ≤ 4 * H(U) + 4 * H(V) + 3 * H(U + V)`. -/
theorem tao_vu_sum_diff_ent_le {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {p : Ω → ℝ} (hp : IsProb p) (U V : Ω → G) :
    5 * ent p (fun ω => (U ω, V ω)) + ent p (fun ω => U ω - V ω) ≤
      4 * ent p U + 4 * ent p V + 3 * ent p (fun ω => U ω + V ω) := by
  let IU : Finset G := Finset.univ.image U
  let IV : Finset G := Finset.univ.image V
  let p₀ : Ω₀T IU IV → ℝ := fun q => massOf p (fun ω => (U ω, V ω)) (q.1.1, q.2.1)
  have hUV_sub : Finset.univ.image (fun ω => (U ω, V ω)) ⊆ IU ×ˢ IV := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ω, hω, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem U hω, Finset.mem_image_of_mem V hω⟩
  have hp₀_prob : IsProb p₀ := by
    refine ⟨fun q => massOf_nonneg hp.nonneg _ _, ?_⟩
    change ∑ q : ↥IU × ↥IV, massOf p (fun ω => (U ω, V ω)) (q.1.1, q.2.1) = 1
    rw [Fintype.sum_prod_type, Finset.univ_eq_attach, Finset.univ_eq_attach]
    rw [Finset.sum_attach IU (fun a => ∑ b ∈ IV.attach, massOf p (fun ω => (U ω, V ω)) (a, b.1))]
    have hinner : ∀ a ∈ IU,
        (∑ b ∈ IV.attach, massOf p (fun ω => (U ω, V ω)) (a, b.1)) =
          ∑ b ∈ IV, massOf p (fun ω => (U ω, V ω)) (a, b) :=
      fun a _ => Finset.sum_attach IV (fun b => massOf p (fun ω => (U ω, V ω)) (a, b))
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product,
        sum_massOf_superset p (fun ω => (U ω, V ω)) hUV_sub, hp.sum_eq_one]
  let val₀ : Ω₀T IU IV → G × G := fun q => (q.1.1, q.2.1)
  have hmass₀ : ∀ g : G × G, massOf p₀ val₀ g = massOf p (fun ω => (U ω, V ω)) g := by
    intro ⟨u, v⟩
    by_cases huv : u ∈ IU ∧ v ∈ IV
    · rcases huv with ⟨hu, hv⟩
      let q₀ : Ω₀T IU IV := (⟨u, hu⟩, ⟨v, hv⟩)
      have hfilt : Finset.univ.filter (fun q : Ω₀T IU IV => val₀ q = (u, v)) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
          exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
        · rintro rfl
          rfl
      unfold massOf
      rw [hfilt, Finset.sum_singleton]
      rfl
    · have h0_lhs : massOf p₀ val₀ (u, v) = 0 := by
        unfold massOf
        refine Finset.sum_eq_zero (fun q hq => ?_)
        rw [Finset.mem_filter] at hq
        rcases Prod.ext_iff.mp hq.2 with ⟨rfl, rfl⟩
        exact (huv ⟨q.1.2, q.2.2⟩).elim
      have h0_rhs : massOf p (fun ω => (U ω, V ω)) (u, v) = 0 := by
        apply massOf_eq_zero_of_not_mem_image
        intro hmem
        have hp_mem := Finset.mem_product.mp (hUV_sub hmem)
        exact huv hp_mem
      rw [h0_lhs, h0_rhs]
  have hent_p₀ : ent p₀ id = ent p (fun ω => (U ω, V ω)) := by
    have hinj : Function.Injective val₀ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    rw [← ent_comp_injective p₀ id hinj]
    exact ent_eq_of_massOf_eq hmass₀
  have hent_U₀ : ent p₀ (fun q => q.1.1) = ent p U :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.fst)
  have hent_V₀ : ent p₀ (fun q => q.2.1) = ent p V :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ Prod.snd)
  have hent_sum₀ : ent p₀ (fun q => q.1.1 + q.2.1) = ent p (fun ω => U ω + V ω) :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ (fun g => g.1 + g.2))
  have hent_diff₀ : ent p₀ (fun q => q.1.1 - q.2.1) = ent p (fun ω => U ω - V ω) :=
    ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass₀ (fun g => g.1 - g.2))
  -- Step 1: couple two copies of `p₀` over `q.1` (`U`)
  let Z₀ : Ω₀T IU IV → ↥IU := Prod.fst
  let p₁ : Ω₁T IU IV → ℝ := fiberProd p₀ Z₀ p₀ Z₀
  have hp₁_prob : IsProb p₁ := fiberProd_isProb (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl)
  have hent_Z₀ : ent p₀ Z₀ = ent p U := by
    rw [← hent_U₀, ← ent_comp_injective p₀ Z₀ Subtype.val_injective]
  have hent_p₁ : ent p₁ id = 2 * ent p (fun ω => (U ω, V ω)) - ent p U := by
    have hid := ent_id_fiberProd (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl)
    change ent p₁ id = ent p₀ id + ent p₀ id - ent p₀ Z₀ at hid
    linarith
  -- Step 2: couple two copies of `p₁` over `(b, c)`
  let ZBC : Ω₁T IU IV → ↥IV × ↥IV := fun x => (x.1.2, x.2.2)
  let p₂ : Ω₂T IU IV → ℝ := fiberProd p₁ ZBC p₁ ZBC
  have hp₂_prob : IsProb p₂ := fiberProd_isProb (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob hp₁_prob (fun _ => rfl)
  have hent_ZBC_le : ent p₁ ZBC ≤ 2 * ent p V := by
    have hsub := ent_pair_le hp₁_prob (fun x : Ω₁T IU IV => x.1.2) (fun x : Ω₁T IU IV => x.2.2)
    have hb : ent p₁ (fun x : Ω₁T IU IV => x.1.2) = ent p V := by
      rw [← ent_comp_injective p₁ (fun x : Ω₁T IU IV => x.1.2) Subtype.val_injective, ← hent_V₀]
      exact ent_eq_of_massOf_eq
        (massOf_fiberProd_fst (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob (fun _ => rfl)
          (fun q : Ω₀T IU IV => q.2.1))
    have hc : ent p₁ (fun x : Ω₁T IU IV => x.2.2) = ent p V := by
      rw [← ent_comp_injective p₁ (fun x : Ω₁T IU IV => x.2.2) Subtype.val_injective, ← hent_V₀]
      exact ent_eq_of_massOf_eq
        (massOf_fiberProd_snd (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl)
          (fun q : Ω₀T IU IV => q.2.1))
    linarith
  have hent_p₂ : 4 * ent p (fun ω => (U ω, V ω)) - 2 * ent p U - 2 * ent p V ≤ ent p₂ id := by
    have hid := ent_id_fiberProd (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob hp₁_prob (fun _ => rfl)
    change ent p₂ id = ent p₁ id + ent p₁ id - ent p₁ ZBC at hid
    linarith
  -- Step 3: couple `p₂` and `p₁` over `(a + b, c)`
  let ZSC₁ : Ω₁T IU IV → G × ↥IV := fun x => (x.1.1.1 + x.1.2.1, x.2.2)
  let ZSC₂ : Ω₂T IU IV → G × ↥IV := fun y => ZSC₁ y.1
  have hmarg_SC : ∀ z : G × ↥IV, massOf p₂ ZSC₂ z = massOf p₁ ZSC₁ z :=
    massOf_fiberProd_fst (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob (fun _ => rfl) ZSC₁
  let p₃ : Ω₃T IU IV → ℝ := fiberProd p₂ ZSC₂ p₁ ZSC₁
  have hp₃_prob : IsProb p₃ := fiberProd_isProb hp₂_prob hp₁_prob hmarg_SC
  have hent_ZSC_le : ent p₁ ZSC₁ ≤ ent p (fun ω => U ω + V ω) + ent p V := by
    have hsub := ent_pair_le hp₁_prob
      (fun x : Ω₁T IU IV => x.1.1.1 + x.1.2.1) (fun x : Ω₁T IU IV => x.2.2)
    have hs : ent p₁ (fun x : Ω₁T IU IV => x.1.1.1 + x.1.2.1) = ent p (fun ω => U ω + V ω) := by
      rw [← hent_sum₀]
      exact ent_eq_of_massOf_eq
        (massOf_fiberProd_fst (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob (fun _ => rfl)
          (fun q : Ω₀T IU IV => q.1.1 + q.2.1))
    have hc : ent p₁ (fun x : Ω₁T IU IV => x.2.2) = ent p V := by
      rw [← ent_comp_injective p₁ (fun x : Ω₁T IU IV => x.2.2) Subtype.val_injective, ← hent_V₀]
      exact ent_eq_of_massOf_eq
        (massOf_fiberProd_snd (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl)
          (fun q : Ω₀T IU IV => q.2.1))
    linarith
  have hent_p₃_lower :
      6 * ent p (fun ω => (U ω, V ω)) - 3 * ent p U - 3 * ent p V -
        ent p (fun ω => U ω + V ω) ≤ ent p₃ id := by
    have hid := ent_id_fiberProd hp₂_prob hp₁_prob hmarg_SC
    change ent p₃ id = ent p₂ id + ent p₁ id - ent p₂ ZSC₂ at hid
    have heqZ : ent p₂ ZSC₂ = ent p₁ ZSC₁ := ent_eq_of_massOf_eq hmarg_SC
    linarith
  -- Upper bound on `ent p₃ id` via the 4-coordinate projection `W = (a, d + b, f, e + c)` and `d`
  let W₁ : Ω₃T IU IV → G := fun ω => ω.1.1.1.1.1
  let W₂ : Ω₃T IU IV → G := fun ω => ω.1.2.1.1.1 + ω.1.1.1.2.1
  let W₃ : Ω₃T IU IV → G := fun ω => ω.2.1.2.1
  let W₄ : Ω₃T IU IV → G := fun ω => ω.2.1.1.1 + ω.1.1.2.2.1
  let Wmap : Ω₃T IU IV → (G × G) × (G × G) := fun ω => ((W₁ ω, W₂ ω), (W₃ ω, W₄ ω))
  let Dmap : Ω₃T IU IV → G := fun ω => ω.1.2.1.1.1
  -- Support constraints on `ω : Ω₃T IU IV` when `p₃ ω ≠ 0`
  have hsupp : ∀ ω : Ω₃T IU IV, p₃ ω ≠ 0 →
      ω.1.1.1.1 = ω.1.1.2.1 ∧
      ω.1.2.1.1 = ω.1.2.2.1 ∧
      ω.2.1.1 = ω.2.2.1 ∧
      ω.1.1.1.2 = ω.1.2.1.2 ∧
      ω.1.1.2.2 = ω.1.2.2.2 ∧
      ω.1.1.1.1.1 + ω.1.1.1.2.1 = ω.2.1.1.1 + ω.2.1.2.1 ∧
      ω.1.1.2.2 = ω.2.2.2 := by
    intro ω hω
    obtain ⟨hZ3, hp2_ne, hp1_r_ne⟩ := fiberProd_eq_of_ne_zero hω
    obtain ⟨hZ2, hp1_l1_ne, hp1_l2_ne⟩ := fiberProd_eq_of_ne_zero hp2_ne
    obtain ⟨ha_eq, _, _⟩ := fiberProd_eq_of_ne_zero hp1_l1_ne
    obtain ⟨hd_eq, _, _⟩ := fiberProd_eq_of_ne_zero hp1_l2_ne
    obtain ⟨he_eq, _, _⟩ := fiberProd_eq_of_ne_zero hp1_r_ne
    rcases Prod.ext_iff.mp hZ2 with ⟨hb_eq, hc_eq⟩
    rcases Prod.ext_iff.mp hZ3 with ⟨hsum_eq, hc3_eq⟩
    exact ⟨ha_eq, hd_eq, he_eq, hb_eq, hc_eq, hsum_eq, hc3_eq⟩
  -- `(Wmap, Dmap)` is injective on the positive-mass support of `p₃`
  have hent_WD_eq : ent p₃ (fun ω => (Wmap ω, Dmap ω)) = ent p₃ id := by
    simpa using ent_comp_injOn_support p₃ id (fun ω => (Wmap ω, Dmap ω)) (by
      intro ω ω' hω hω' heq
      obtain ⟨ha, hd, he, hb, hc, hsum, hc3⟩ := hsupp ω hω
      obtain ⟨ha', hd', he', hb', hc', hsum', hc3'⟩ := hsupp ω' hω'
      rcases Prod.ext_iff.mp heq with ⟨hW, hD⟩
      rcases Prod.ext_iff.mp hW with ⟨hW12, hW34⟩
      rcases Prod.ext_iff.mp hW12 with ⟨hW1, hW2⟩
      rcases Prod.ext_iff.mp hW34 with ⟨hW3, hW4⟩
      change ω.1.1.1.1.1 = ω'.1.1.1.1.1 at hW1
      change ω.1.2.1.1.1 + ω.1.1.1.2.1 = ω'.1.2.1.1.1 + ω'.1.1.1.2.1 at hW2
      change ω.2.1.2.1 = ω'.2.1.2.1 at hW3
      change ω.2.1.1.1 + ω.1.1.2.2.1 = ω'.2.1.1.1 + ω'.1.1.2.2.1 at hW4
      change ω.1.2.1.1.1 = ω'.1.2.1.1.1 at hD
      have hb_val : ω.1.1.1.2.1 = ω'.1.1.1.2.1 := by
        rw [hD] at hW2
        exact add_left_cancel hW2
      have he_val : ω.2.1.1.1 = ω'.2.1.1.1 := by
        have h1 : ω.2.1.1.1 + ω.2.1.2.1 = ω'.2.1.1.1 + ω'.2.1.2.1 := by
          rw [← hsum, ← hsum', hW1, hb_val]
        rw [hW3] at h1
        exact add_right_cancel h1
      have hc_val : ω.1.1.2.2.1 = ω'.1.1.2.2.1 := by
        rw [he_val] at hW4
        exact add_left_cancel hW4
      have ha_sub : ω.1.1.1.1 = ω'.1.1.1.1 := Subtype.ext hW1
      have hd_sub : ω.1.2.1.1 = ω'.1.2.1.1 := Subtype.ext hD
      have hb_sub : ω.1.1.1.2 = ω'.1.1.1.2 := Subtype.ext hb_val
      have hf_sub : ω.2.1.2 = ω'.2.1.2 := Subtype.ext hW3
      have he_sub : ω.2.1.1 = ω'.2.1.1 := Subtype.ext he_val
      have hc_sub : ω.1.1.2.2 = ω'.1.1.2.2 := Subtype.ext hc_val
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · exact Prod.ext ha_sub hb_sub
          · exact Prod.ext (ha.symm.trans (ha_sub.trans ha')) hc_sub
        · apply Prod.ext
          · exact Prod.ext hd_sub (hb.symm.trans (hb_sub.trans hb'))
          · exact Prod.ext (hd.symm.trans (hd_sub.trans hd')) (hc.symm.trans (hc_sub.trans hc'))
      · apply Prod.ext
        · exact Prod.ext he_sub hf_sub
        · exact Prod.ext (he.symm.trans (he_sub.trans he')) (hc3.symm.trans (hc_sub.trans hc3')))
  -- Apply conditional data processing via `g(w₁, w₂, w₃, w₄) = w₂ - w₃ + w₁ - w₄ = d - c`
  let gDiff : (G × G) × (G × G) → G := fun w => w.1.2 - w.2.1 + w.1.1 - w.2.2
  have hcond := ent_cond_comp_le hp₃_prob Wmap Dmap gDiff
  -- On support of `p₃`, `gDiff (Wmap ω) = d - c` where `(d, c) = (ω.1.2.2.1, ω.1.2.2.2)` has law `p₀`
  let dcMap : Ω₃T IU IV → G × G := fun ω => (ω.1.2.2.1.1, ω.1.2.2.2.1)
  have hmass_dc : ∀ q : G × G, massOf p₃ dcMap q = massOf p (fun ω => (U ω, V ω)) q := by
    intro q
    have h1 := massOf_fiberProd_fst hp₂_prob hmarg_SC
      (fun y : Ω₂T IU IV => (y.2.2.1.1, y.2.2.2.1)) q
    have h2 := massOf_fiberProd_snd (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob hp₁_prob (fun _ => rfl)
      (fun x : Ω₁T IU IV => (x.2.1.1, x.2.2.1)) q
    have h3 := massOf_fiberProd_snd (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl) val₀ q
    exact h1.trans (h2.trans (h3.trans (hmass₀ q)))
  have hgDiff_eq_supp : ∀ ω : Ω₃T IU IV, p₃ ω ≠ 0 →
      gDiff (Wmap ω) = ω.1.2.2.1.1 - ω.1.2.2.2.1 ∧ Dmap ω = ω.1.2.2.1.1 := by
    intro ω hω
    obtain ⟨_, hd, _, hb, hc, hsum, _⟩ := hsupp ω hω
    have hd_val : ω.1.2.1.1.1 = ω.1.2.2.1.1 := congrArg Subtype.val hd
    have hb_val : ω.1.1.1.2.1 = ω.1.2.1.2.1 := congrArg Subtype.val hb
    have hc_val : ω.1.1.2.2.1 = ω.1.2.2.2.1 := congrArg Subtype.val hc
    refine ⟨?_, hd_val⟩
    change (ω.1.2.1.1.1 + ω.1.1.1.2.1) - ω.2.1.2.1 + ω.1.1.1.1.1 -
      (ω.2.1.1.1 + ω.1.1.2.2.1) = ω.1.2.2.1.1 - ω.1.2.2.2.1
    -- In an abelian group: `(d + b) - f + a - (e + c)` with `a + b = e + f` equals `d - c`
    have hlin : (ω.1.2.1.1.1 + ω.1.1.1.2.1) - ω.2.1.2.1 + ω.1.1.1.1.1 -
        (ω.2.1.1.1 + ω.1.1.2.2.1) =
        ω.1.2.1.1.1 + (ω.1.1.1.1.1 + ω.1.1.1.2.1) -
          (ω.2.1.1.1 + ω.2.1.2.1) - ω.1.1.2.2.1 := by abel
    rw [hlin, hsum, add_sub_cancel_right, hd_val, hc_val]
  have hent_gDiff : ent p₃ (fun ω => gDiff (Wmap ω)) = ent p (fun ω => U ω - V ω) := by
    have h1 : ent p₃ (fun ω => gDiff (Wmap ω)) = ent p₃ (fun ω => (dcMap ω).1 - (dcMap ω).2) :=
      ent_eq_of_massOf_eq (massOf_congr_of_ne_zero p₃ _ _ (fun ω hω => (hgDiff_eq_supp ω hω).1))
    rw [h1]
    exact ent_eq_of_massOf_eq (massOf_comp_eq_of_massOf_eq hmass_dc (fun q => q.1 - q.2))
  have hent_gDiff_D : ent p₃ (fun ω => (gDiff (Wmap ω), Dmap ω)) =
      ent p (fun ω => (U ω, V ω)) := by
    have h1 : ent p₃ (fun ω => (gDiff (Wmap ω), Dmap ω)) =
        ent p₃ (fun ω => ((dcMap ω).1 - (dcMap ω).2, (dcMap ω).1)) :=
      ent_eq_of_massOf_eq (massOf_congr_of_ne_zero p₃ _ _ (fun ω hω =>
        Prod.ext (hgDiff_eq_supp ω hω).1 (hgDiff_eq_supp ω hω).2))
    have hinj : Function.Injective (fun q : G × G => (q.1 - q.2, q.1)) := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have hx : x₁ = x₂ := congrArg Prod.snd h
      have hd : x₁ - y₁ = x₂ - y₂ := congrArg Prod.fst h
      subst hx
      have h' : x₁ - (x₁ - y₁) = x₁ - (x₁ - y₂) := congrArg (x₁ - ·) hd
      simpa [sub_sub_cancel] using h'
    rw [h1, ent_comp_injective p₃ dcMap hinj]
    exact ent_eq_of_massOf_eq hmass_dc
  -- Marginal entropies of `W₁, W₂, W₃, W₄`
  have hent_W₁ : ent p₃ W₁ = ent p U := by
    rw [← hent_U₀]
    refine ent_eq_of_massOf_eq (fun u => ?_)
    have h1 := massOf_fiberProd_fst hp₂_prob hmarg_SC (fun y : Ω₂T IU IV => y.1.1.1.1) u
    have h2 := massOf_fiberProd_fst (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob (fun _ => rfl)
      (fun x : Ω₁T IU IV => x.1.1.1) u
    have h3 := massOf_fiberProd_fst (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀T IU IV => q.1.1) u
    exact h1.trans (h2.trans h3)
  have hent_W₂ : ent p₃ W₂ = ent p (fun ω => U ω + V ω) := by
    have hsupp_W₂ : ∀ ω : Ω₃T IU IV, p₃ ω ≠ 0 → W₂ ω = ω.1.2.1.1.1 + ω.1.2.1.2.1 := by
      intro ω hω
      obtain ⟨_, _, _, hb, _, _, _⟩ := hsupp ω hω
      change ω.1.2.1.1.1 + ω.1.1.1.2.1 = ω.1.2.1.1.1 + ω.1.2.1.2.1
      rw [congrArg Subtype.val hb]
    rw [ent_eq_of_massOf_eq (massOf_congr_of_ne_zero p₃ _ _ hsupp_W₂), ← hent_sum₀]
    refine ent_eq_of_massOf_eq (fun s => ?_)
    have h1 := massOf_fiberProd_fst hp₂_prob hmarg_SC
      (fun y : Ω₂T IU IV => y.2.1.1.1 + y.2.1.2.1) s
    have h2 := massOf_fiberProd_snd (Z₁ := ZBC) (Z₂ := ZBC) hp₁_prob hp₁_prob (fun _ => rfl)
      (fun x : Ω₁T IU IV => x.1.1.1 + x.1.2.1) s
    have h3 := massOf_fiberProd_fst (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀T IU IV => q.1.1 + q.2.1) s
    exact h1.trans (h2.trans h3)
  have hent_W₃ : ent p₃ W₃ = ent p V := by
    rw [← hent_V₀]
    refine ent_eq_of_massOf_eq (fun v => ?_)
    have h1 := massOf_fiberProd_snd hp₂_prob hp₁_prob hmarg_SC (fun x : Ω₁T IU IV => x.1.2.1) v
    have h2 := massOf_fiberProd_fst (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob (fun _ => rfl)
      (fun q : Ω₀T IU IV => q.2.1) v
    exact h1.trans h2
  have hent_W₄ : ent p₃ W₄ = ent p (fun ω => U ω + V ω) := by
    have hsupp_W₄ : ∀ ω : Ω₃T IU IV, p₃ ω ≠ 0 → W₄ ω = ω.2.2.1.1 + ω.2.2.2.1 := by
      intro ω hω
      obtain ⟨_, _, he, _, _, _, hc3⟩ := hsupp ω hω
      change ω.2.1.1.1 + ω.1.1.2.2.1 = ω.2.2.1.1 + ω.2.2.2.1
      rw [congrArg Subtype.val he, congrArg Subtype.val hc3]
    rw [ent_eq_of_massOf_eq (massOf_congr_of_ne_zero p₃ _ _ hsupp_W₄), ← hent_sum₀]
    refine ent_eq_of_massOf_eq (fun s => ?_)
    have h1 := massOf_fiberProd_snd hp₂_prob hp₁_prob hmarg_SC
      (fun x : Ω₁T IU IV => x.2.1.1 + x.2.2.1) s
    have h2 := massOf_fiberProd_snd (Z₁ := Z₀) (Z₂ := Z₀) hp₀_prob hp₀_prob (fun _ => rfl)
      (fun q : Ω₀T IU IV => q.1.1 + q.2.1) s
    exact h1.trans h2
  have hent_W_le :
      ent p₃ Wmap ≤ ent p U + ent p V + 2 * ent p (fun ω => U ω + V ω) := by
    have h12_34 := ent_pair_le hp₃_prob (fun ω => (W₁ ω, W₂ ω)) (fun ω => (W₃ ω, W₄ ω))
    have h12 := ent_pair_le hp₃_prob W₁ W₂
    have h34 := ent_pair_le hp₃_prob W₃ W₄
    change ent p₃ (fun ω => ((W₁ ω, W₂ ω), (W₃ ω, W₄ ω))) ≤ _
    linarith
  linarith

/-- **Abelian-group `6 H(U - V)` inequality** (Lau & Nair, `arXiv:2312.11017`, Corollary 3):
`6 * H(U - V) ≤ 4 * H(U) + 4 * H(V) + 3 * H(U + V)` on any abelian group `G`. -/
theorem sum_diff_six_ent_le {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {p : Ω → ℝ} (hp : IsProb p) (U V : Ω → G) :
    6 * ent p (fun ω => U ω - V ω) ≤
      4 * ent p U + 4 * ent p V + 3 * ent p (fun ω => U ω + V ω) := by
  have htv := tao_vu_sum_diff_ent_le hp U V
  have hle : ent p (fun ω => U ω - V ω) ≤ ent p (fun ω => (U ω, V ω)) :=
    ent_comp_le hp (fun ω => (U ω, V ω)) (fun q => q.1 - q.2)
  linarith

end AbelianGroupBound

/-! ## Section 3: Harmonic Primes `p = 5` and `p = 7` (`≤ 11/6` Upper Bound) -/

section HarmonicPrimes

private lemma two_nsmul_eq_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (d : M) :
    (2 : ℕ) • d = (2 : R) • d := by
  rw [two_nsmul, ← one_add_one_eq_two, add_smul, one_smul]

private lemma three_nsmul_eq_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (d : M) :
    (3 : ℕ) • d = (3 : R) • d := by
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  have h3R : (3 : R) = 2 + 1 := by norm_num
  rw [h3, h3R, add_nsmul, add_smul, one_nsmul, one_smul, two_nsmul_eq_smul (R := R)]

private lemma smul_injective_of_left_inv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {c c_inv : R} (hc : c_inv * c = 1) :
    Function.Injective (fun v : M => c • v) := by
  intro v₁ v₂ h
  have h' := congrArg (fun v : M => c_inv • v) h
  simpa [smul_smul, hc] using h'

/-- **C02 Part 1 (`p = 5`)** on any `ZMod 5`-module `M`:
`6 * H(X + 3 • D) ≤ 11 * max(H(X), H(X + D), H(X + 2 • D))`. -/
theorem four_ap_upper_mod_five {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 5) M] [DecidableEq M]
    {p : Ω → ℝ} (hp : IsProb p) (X D : Ω → M) :
    6 * ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (ent p X) (max (ent p (fun ω => X ω + D ω))
        (ent p (fun ω => X ω + 2 • D ω))) := by
  let U : Ω → M := fun ω => (3 : ZMod 5) • (X ω + D ω)
  let V : Ω → M := fun ω => X ω + 2 • D ω
  have hsd := sum_diff_six_ent_le hp U V
  have hinj3 : Function.Injective (fun v : M => (3 : ZMod 5) • v) :=
    smul_injective_of_left_inv (c := (3 : ZMod 5)) (c_inv := (2 : ZMod 5)) (by decide)
  have hinj2 : Function.Injective (fun v : M => (2 : ZMod 5) • v) :=
    smul_injective_of_left_inv (c := (2 : ZMod 5)) (c_inv := (3 : ZMod 5)) (by decide)
  have hU : ent p U = ent p (fun ω => X ω + D ω) :=
    ent_comp_injective p (fun ω => X ω + D ω) hinj3
  have hsum_id : (fun ω => U ω + V ω) = (fun ω => -(X ω)) := by
    funext ω
    change (3 : ZMod 5) • (X ω + D ω) + (X ω + 2 • D ω) = -(X ω)
    rw [two_nsmul_eq_smul (R := ZMod 5), smul_add]
    have hx1 : X ω = (1 : ZMod 5) • X ω := (one_smul _ _).symm
    have hxn : -(X ω) = (-1 : ZMod 5) • X ω := by simp
    rw [hxn]
    nth_rewrite 2 [hx1]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    have h31 : ((3 : ZMod 5) + 1) = (-1 : ZMod 5) := by decide
    have h32 : ((3 : ZMod 5) + 2) = (0 : ZMod 5) := by decide
    rw [h31, h32, zero_smul, add_zero]
  have hUV_sum : ent p (fun ω => U ω + V ω) = ent p X := by
    rw [hsum_id]
    exact ent_comp_injective p X neg_injective
  have hdiff_id : (fun ω => U ω - V ω) = (fun ω => (2 : ZMod 5) • (X ω + 3 • D ω)) := by
    funext ω
    change (3 : ZMod 5) • (X ω + D ω) - (X ω + 2 • D ω) = (2 : ZMod 5) • (X ω + 3 • D ω)
    rw [two_nsmul_eq_smul (R := ZMod 5), three_nsmul_eq_smul (R := ZMod 5)]
    have hsub_smul : (3 : ZMod 5) • (X ω + D ω) - (X ω + (2 : ZMod 5) • D ω) =
        (3 : ZMod 5) • (X ω + D ω) + (-1 : ZMod 5) • (X ω + (2 : ZMod 5) • D ω) := by
      rw [neg_one_smul]
      abel
    rw [hsub_smul, smul_add, smul_add, smul_add, smul_smul, smul_smul,
        add_add_add_comm, ← add_smul, ← add_smul]
    have hc1 : ((3 : ZMod 5) + (-1)) = (2 : ZMod 5) := by decide
    have hc2 : ((3 : ZMod 5) + (-1) * 2) = ((2 : ZMod 5) * 3) := by decide
    rw [hc1, hc2]
  have hUV_diff : ent p (fun ω => U ω - V ω) = ent p (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective p (fun ω => X ω + 3 • D ω) hinj2
  rw [hUV_diff, hU, hUV_sum] at hsd
  let Mmax := max (ent p X) (max (ent p (fun ω => X ω + D ω)) (ent p (fun ω => X ω + 2 • D ω)))
  have h0 : ent p X ≤ Mmax := le_max_left _ _
  have h1 : ent p (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent p V ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **C02 Part 1 (`p = 5`)** specialized to `𝔽_5^n = (Fin n → ZMod 5)`. -/
theorem four_ap_upper_five {Ω : Type*} [Fintype Ω] (n : ℕ)
    {p : Ω → ℝ} (hp : IsProb p) (X D : Ω → (Fin n → ZMod 5)) :
    6 * ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (ent p X) (max (ent p (fun ω => X ω + D ω))
        (ent p (fun ω => X ω + 2 • D ω))) :=
  four_ap_upper_mod_five hp X D

/-- **C02 Part 1 (`p = 7`)** on any `ZMod 7`-module `M`:
`6 * H(X + 3 • D) ≤ 11 * max(H(X), H(X + D), H(X + 2 • D))`. -/
theorem four_ap_upper_mod_seven {Ω M : Type*} [Fintype Ω]
    [AddCommGroup M] [Module (ZMod 7) M] [DecidableEq M]
    {p : Ω → ℝ} (hp : IsProb p) (X D : Ω → M) :
    6 * ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (ent p X) (max (ent p (fun ω => X ω + D ω))
        (ent p (fun ω => X ω + 2 • D ω))) := by
  let U : Ω → M := X
  let V : Ω → M := fun ω => (5 : ZMod 7) • (X ω + D ω)
  have hsd := sum_diff_six_ent_le hp U V
  have hinj5 : Function.Injective (fun v : M => (5 : ZMod 7) • v) :=
    smul_injective_of_left_inv (c := (5 : ZMod 7)) (c_inv := (3 : ZMod 7)) (by decide)
  have hinj3 : Function.Injective (fun v : M => (3 : ZMod 7) • v) :=
    smul_injective_of_left_inv (c := (3 : ZMod 7)) (c_inv := (5 : ZMod 7)) (by decide)
  have hV : ent p V = ent p (fun ω => X ω + D ω) :=
    ent_comp_injective p (fun ω => X ω + D ω) hinj5
  have hsum_id : (fun ω => U ω + V ω) = (fun ω => -(X ω + 2 • D ω)) := by
    funext ω
    change X ω + (5 : ZMod 7) • (X ω + D ω) = -(X ω + 2 • D ω)
    rw [two_nsmul_eq_smul (R := ZMod 7), smul_add]
    have hx1 : X ω = (1 : ZMod 7) • X ω := (one_smul _ _).symm
    have hneg_rhs : -(X ω + (2 : ZMod 7) • D ω) =
        (-1 : ZMod 7) • X ω + ((-1 : ZMod 7) * 2) • D ω := by
      rw [← smul_smul, neg_one_smul, neg_one_smul]
      abel
    rw [hneg_rhs]
    nth_rewrite 1 [hx1]
    rw [← add_assoc, ← add_smul]
    have hc1 : ((1 : ZMod 7) + 5) = (-1 : ZMod 7) := by decide
    have hc2 : (5 : ZMod 7) = (-1 : ZMod 7) * 2 := by decide
    rw [hc1, hc2]
  have hUV_sum : ent p (fun ω => U ω + V ω) = ent p (fun ω => X ω + 2 • D ω) := by
    rw [hsum_id]
    exact ent_comp_injective p (fun ω => X ω + 2 • D ω) neg_injective
  have hdiff_id : (fun ω => U ω - V ω) = (fun ω => (3 : ZMod 7) • (X ω + 3 • D ω)) := by
    funext ω
    change X ω - (5 : ZMod 7) • (X ω + D ω) = (3 : ZMod 7) • (X ω + 3 • D ω)
    rw [three_nsmul_eq_smul (R := ZMod 7)]
    have hsub_smul : X ω - (5 : ZMod 7) • (X ω + D ω) =
        (1 : ZMod 7) • X ω + (-5 : ZMod 7) • (X ω + D ω) := by
      rw [one_smul, neg_smul]
      abel
    rw [hsub_smul, smul_add, smul_add, smul_smul, ← add_assoc, ← add_smul]
    have hc1 : ((1 : ZMod 7) + (-5)) = (3 : ZMod 7) := by decide
    have hc2 : (-5 : ZMod 7) = (3 : ZMod 7) * 3 := by decide
    rw [hc1, hc2]
  have hUV_diff : ent p (fun ω => U ω - V ω) = ent p (fun ω => X ω + 3 • D ω) := by
    rw [hdiff_id]
    exact ent_comp_injective p (fun ω => X ω + 3 • D ω) hinj3
  rw [hUV_diff, hV, hUV_sum] at hsd
  let Mmax := max (ent p X) (max (ent p (fun ω => X ω + D ω)) (ent p (fun ω => X ω + 2 • D ω)))
  have h0 : ent p U ≤ Mmax := le_max_left _ _
  have h1 : ent p (fun ω => X ω + D ω) ≤ Mmax := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ent p (fun ω => X ω + 2 • D ω) ≤ Mmax := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **C02 Part 1 (`p = 7`)** specialized to `𝔽_7^n = (Fin n → ZMod 7)`. -/
theorem four_ap_upper_seven {Ω : Type*} [Fintype Ω] (n : ℕ)
    {p : Ω → ℝ} (hp : IsProb p) (X D : Ω → (Fin n → ZMod 7)) :
    6 * ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (ent p X) (max (ent p (fun ω => X ω + D ω))
        (ent p (fun ω => X ω + 2 • D ω))) :=
  four_ap_upper_mod_seven hp X D

end HarmonicPrimes

/-! ## Section 4: Non-Harmonic Primes `p ≥ 11` (`> 11/6` Hexagonal Witness) -/

section NonHarmonicPrimes

/-- Probability weights `(3/9, 1/9, 1/9, 1/9, 1/9, 1/9, 1/9)` on `Fin 7`. -/
def hexWeight : Fin 7 → ℝ :=
  fun i => if i = 0 then (3 : ℝ) / 9 else (1 : ℝ) / 9

lemma isProb_hexWeight : IsProb hexWeight where
  nonneg i := by
    unfold hexWeight
    split_ifs <;> norm_num
  sum_eq_one := by
    simp [hexWeight, Fin.sum_univ_succ]
    norm_num

/-- Basepoints `X` of the 7 integer 4-APs on the hexagonal shell `u^2 + u v + v^2 ≤ 1`. -/
def hexXInt : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => -2

/-- Common differences `D` of the 7 integer 4-APs on the hexagonal shell. -/
def hexDInt : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -2
  | ⟨6, _⟩ => 2

private def hexA₁Int : Fin 7 → ℤ := fun i => hexXInt i + hexDInt i
private def hexA₂Int : Fin 7 → ℤ := fun i => hexXInt i + 2 * hexDInt i
private def hexA₃Int : Fin 7 → ℤ := fun i => hexXInt i + 3 * hexDInt i

private lemma intCast_eq_of_small {p : ℕ} (hp : 11 ≤ p) {x y : ℤ}
    (hx1 : -4 ≤ x) (hx2 : x ≤ 4) (hy1 : -4 ≤ y) (hy2 : y ≤ 4)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  by_contra hne
  have h0 : ((x - y : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact h
  have hdvd : (p : ℤ) ∣ (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp h0
  rcases hdvd with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro hmz
    rw [hmz, mul_zero] at hm
    exact hne (sub_eq_zero.mp hm)
  have hnat : (x - y).natAbs = p * m.natAbs := by
    rw [hm, Int.natAbs_mul, Int.natAbs_natCast]
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
  have hp_le : p ≤ p * m.natAbs := Nat.le_mul_of_pos_right p hm_pos
  have hub : (x - y).natAbs ≤ 8 := by omega
  omega

private lemma hex_bounds :
    (∀ i : Fin 7, -4 ≤ hexXInt i ∧ hexXInt i ≤ 4) ∧
    (∀ i : Fin 7, -4 ≤ hexA₁Int i ∧ hexA₁Int i ≤ 4) ∧
    (∀ i : Fin 7, -4 ≤ hexA₂Int i ∧ hexA₂Int i ≤ 4) ∧
    (∀ i : Fin 7, -4 ≤ hexA₃Int i ∧ hexA₃Int i ≤ 4) := by
  decide

private lemma ent_hexXInt :
    ent hexWeight hexXInt =
      Real.negMulLog (5 / 9) + 2 * Real.negMulLog (2 / 9) := by
  have hsub : Finset.univ.image hexXInt ⊆ ({0, 2, -2} : Finset ℤ) := by decide
  rw [ent_eq_sum_superset hexWeight hexXInt hsub]
  have h0 : (0 : ℤ) ∉ ({2, -2} : Finset ℤ) := by decide
  have h2 : (2 : ℤ) ∉ ({-2} : Finset ℤ) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h2, Finset.sum_singleton]
  have hm0 : massOf hexWeight hexXInt 0 = 5 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexXInt i = 0) = {0, 3, 4} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hm2 : massOf hexWeight hexXInt 2 = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexXInt i = 2) = {1, 5} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hmn2 : massOf hexWeight hexXInt (-2) = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexXInt i = -2) = {2, 6} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  rw [hm0, hm2, hmn2]
  ring

private lemma ent_hexA₁Int :
    ent hexWeight hexA₁Int = ent hexWeight hexXInt := by
  rw [ent_hexXInt]
  have hsub : Finset.univ.image hexA₁Int ⊆ ({0, 1, -1} : Finset ℤ) := by decide
  rw [ent_eq_sum_superset hexWeight hexA₁Int hsub]
  have h0 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
  have h1 : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  have hm0 : massOf hexWeight hexA₁Int 0 = 5 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₁Int i = 0) = {0, 5, 6} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hm1 : massOf hexWeight hexA₁Int 1 = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₁Int i = 1) = {1, 3} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hmn1 : massOf hexWeight hexA₁Int (-1) = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₁Int i = -1) = {2, 4} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  rw [hm0, hm1, hmn1]
  ring

private lemma ent_hexA₂Int :
    ent hexWeight hexA₂Int = ent hexWeight hexXInt := by
  rw [ent_hexXInt]
  have hsub : Finset.univ.image hexA₂Int ⊆ ({0, 2, -2} : Finset ℤ) := by decide
  rw [ent_eq_sum_superset hexWeight hexA₂Int hsub]
  have h0 : (0 : ℤ) ∉ ({2, -2} : Finset ℤ) := by decide
  have h2 : (2 : ℤ) ∉ ({-2} : Finset ℤ) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h2, Finset.sum_singleton]
  have hm0 : massOf hexWeight hexA₂Int 0 = 5 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₂Int i = 0) = {0, 1, 2} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hm2 : massOf hexWeight hexA₂Int 2 = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₂Int i = 2) = {3, 6} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  have hmn2 : massOf hexWeight hexA₂Int (-2) = 2 / 9 := by
    unfold massOf
    have hf : Finset.univ.filter (fun i : Fin 7 => hexA₂Int i = -2) = {4, 5} := by decide
    rw [hf]
    simp [hexWeight]
    norm_num
  rw [hm0, hm2, hmn2]
  ring

private lemma ent_hexA₃Int :
    ent hexWeight hexA₃Int =
      Real.negMulLog (3 / 9) + 6 * Real.negMulLog (1 / 9) := by
  have hinj : Function.Injective hexA₃Int := by decide
  have hid := ent_comp_injective hexWeight id hinj
  change ent hexWeight hexA₃Int = ent hexWeight id at hid
  rw [hid, ent_id_eq_sum]
  simp [hexWeight, Fin.sum_univ_succ]

private lemma ent_hexXInt_pos_and_strict_ratio :
    0 < ent hexWeight hexXInt ∧
    11 * ent hexWeight hexXInt < 6 * ent hexWeight hexA₃Int := by
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    rw [h9, Real.log_pow]
    norm_num
  have h_ent0 : ent hexWeight hexXInt =
      (18 * Real.log 3 - 5 * Real.log 5 - 4 * Real.log 2) / 9 := by
    rw [ent_hexXInt]
    simp only [Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), hlog9]
    ring
  have h_ent3 : ent hexWeight hexA₃Int = (15 * Real.log 3) / 9 := by
    rw [ent_hexA₃Int]
    simp only [Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog9]
    ring
  refine ⟨?_, ?_⟩
  · rw [ent_hexXInt]
    have h1 : 0 < Real.negMulLog (5 / 9 : ℝ) := by
      simp only [Real.negMulLog]
      have hl : Real.log (5 / 9 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    have h2 : 0 ≤ Real.negMulLog (2 / 9 : ℝ) :=
      Real.negMulLog_nonneg (by norm_num) (by norm_num)
    linarith
  · rw [h_ent0, h_ent3]
    have hlog3_9 : Real.log (19683 : ℝ) = 9 * Real.log 3 := by
      have e : (19683 : ℝ) = (3 : ℝ) ^ 9 := by norm_num
      rw [e, Real.log_pow]
      norm_num
    have hlog3_27 : Real.log (7625597484987 : ℝ) = 27 * Real.log 3 := by
      have e : (7625597484987 : ℝ) = (19683 : ℝ) ^ 3 := by norm_num
      rw [e, Real.log_pow, hlog3_9]
      ring
    have hlog_lhs : Real.log ((7625597484987 : ℝ) ^ 4) = 108 * Real.log 3 := by
      rw [Real.log_pow, hlog3_27]
      ring
    have hlog50k : Real.log (50000 : ℝ) = 5 * Real.log 5 + 4 * Real.log 2 := by
      have e : (50000 : ℝ) = (3125 : ℝ) * 16 := by norm_num
      have e5 : (3125 : ℝ) = (5 : ℝ) ^ 5 := by norm_num
      have e2 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [e, Real.log_mul (by norm_num) (by norm_num), e5, e2, Real.log_pow, Real.log_pow]
      ring
    have hlog_rhs : Real.log ((50000 : ℝ) ^ 11) = 55 * Real.log 5 + 44 * Real.log 2 := by
      rw [Real.log_pow, hlog50k]
      ring
    have hposA : (0 : ℝ) < (7625597484987 : ℝ) ^ 4 := by norm_num
    have hltA : (7625597484987 : ℝ) ^ 4 < (50000 : ℝ) ^ 11 := by norm_num
    have hlog_lt : Real.log ((7625597484987 : ℝ) ^ 4) < Real.log ((50000 : ℝ) ^ 11) :=
      Real.log_lt_log hposA hltA
    rw [hlog_lhs, hlog_rhs] at hlog_lt
    linarith

/-- **C02 Part 2 (`p ≥ 11`, `n = 1` over `ZMod p`)**:
Explicit `Fin 7` 4-AP law with exact equal positive source entropies
`H(X) = H(X + D) = H(X + 2 • D) > 0` and strict violation `11 * H(X) < 6 * H(X + 3 • D)`. -/
theorem four_ap_lower_ge_eleven_zmod {p : ℕ} (hp : 11 ≤ p) :
    ∃ (w : Fin 7 → ℝ) (X D : Fin 7 → ZMod p),
      IsProb w ∧
      ent w (fun i => X i + D i) = ent w X ∧
      ent w (fun i => X i + 2 • D i) = ent w X ∧
      0 < ent w X ∧
      11 * ent w X < 6 * ent w (fun i => X i + 3 • D i) := by
  let X : Fin 7 → ZMod p := fun i => (hexXInt i : ZMod p)
  let D : Fin 7 → ZMod p := fun i => (hexDInt i : ZMod p)
  refine ⟨hexWeight, X, D, isProb_hexWeight, ?_, ?_, ?_, ?_⟩
  all_goals
    have hb := hex_bounds
    have hX_eq : ent hexWeight X = ent hexWeight hexXInt :=
      ent_comp_injOn_support hexWeight hexXInt (fun z : ℤ => (z : ZMod p))
        (fun i j _ _ h => intCast_eq_of_small hp (hb.1 i).1 (hb.1 i).2 (hb.1 j).1 (hb.1 j).2 h)
  · have hA1_fun : (fun i => X i + D i) = (fun i => (hexA₁Int i : ZMod p)) := by
      funext i; simp [X, D, hexA₁Int]
    have hA1_eq : ent hexWeight (fun i => (hexA₁Int i : ZMod p)) = ent hexWeight hexA₁Int :=
      ent_comp_injOn_support hexWeight hexA₁Int (fun z : ℤ => (z : ZMod p))
        (fun i j _ _ h =>
          intCast_eq_of_small hp (hb.2.1 i).1 (hb.2.1 i).2 (hb.2.1 j).1 (hb.2.1 j).2 h)
    rw [hA1_fun, hA1_eq, hX_eq, ent_hexA₁Int]
  · have hA2_fun : (fun i => X i + 2 • D i) = (fun i => (hexA₂Int i : ZMod p)) := by
      funext i
      change (hexXInt i : ZMod p) + 2 • (hexDInt i : ZMod p) =
        ((hexXInt i + 2 * hexDInt i : ℤ) : ZMod p)
      rw [two_nsmul]
      push_cast
      ring
    have hA2_eq : ent hexWeight (fun i => (hexA₂Int i : ZMod p)) = ent hexWeight hexA₂Int :=
      ent_comp_injOn_support hexWeight hexA₂Int (fun z : ℤ => (z : ZMod p))
        (fun i j _ _ h =>
          intCast_eq_of_small hp (hb.2.2.1 i).1 (hb.2.2.1 i).2 (hb.2.2.1 j).1 (hb.2.2.1 j).2 h)
    rw [hA2_fun, hA2_eq, hX_eq, ent_hexA₂Int]
  · rw [hX_eq]
    exact ent_hexXInt_pos_and_strict_ratio.1
  · have hA3_fun : (fun i => X i + 3 • D i) = (fun i => (hexA₃Int i : ZMod p)) := by
      funext i
      change (hexXInt i : ZMod p) + (2 + 1 : ℕ) • (hexDInt i : ZMod p) =
        ((hexXInt i + 3 * hexDInt i : ℤ) : ZMod p)
      rw [add_nsmul, two_nsmul, one_nsmul]
      push_cast
      ring
    have hA3_eq : ent hexWeight (fun i => (hexA₃Int i : ZMod p)) = ent hexWeight hexA₃Int :=
      ent_comp_injOn_support hexWeight hexA₃Int (fun z : ℤ => (z : ZMod p))
        (fun i j _ _ h =>
          intCast_eq_of_small hp (hb.2.2.2 i).1 (hb.2.2.2 i).2 (hb.2.2.2 j).1 (hb.2.2.2 j).2 h)
    rw [hX_eq, hA3_fun, hA3_eq]
    exact ent_hexXInt_pos_and_strict_ratio.2

private def coordZero (p n : ℕ) (z : ZMod p) : Fin n → ZMod p :=
  fun k => if k.1 = 0 then z else 0

private lemma coordZero_injective {p n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (coordZero p n) := by
  intro a b hab
  have h0 := congrFun hab ⟨0, Nat.zero_lt_of_lt hn⟩
  simpa [coordZero] using h0

private lemma coordZero_add (p n : ℕ) (a b : ZMod p) :
    coordZero p n (a + b) = coordZero p n a + coordZero p n b := by
  funext k
  unfold coordZero
  by_cases hk : k.1 = 0
  · simp [hk]
  · simp [hk]

private lemma coordZero_nsmul (p n : ℕ) : ∀ (m : ℕ) (a : ZMod p),
    coordZero p n (m • a) = m • coordZero p n a
  | 0, a => by funext k; simp [coordZero]
  | m + 1, a => by
      rw [succ_nsmul, succ_nsmul, coordZero_add, coordZero_nsmul p n m a]

/-- **C02 Part 2 (`p ≥ 11`, all `n ≥ 1` on `Fin n → ZMod p`)**:
Embedding into the first coordinate gives the strict `> 11/6` lower bound on `𝔽_p^n`
for every `p ≥ 11` and every `n ≥ 1`. -/
theorem four_ap_lower_ge_eleven {p n : ℕ} (hp : 11 ≤ p) (hn : 1 ≤ n) :
    ∃ (w : Fin 7 → ℝ) (X D : Fin 7 → (Fin n → ZMod p)),
      IsProb w ∧
      ent w (fun i => X i + D i) = ent w X ∧
      ent w (fun i => X i + 2 • D i) = ent w X ∧
      0 < ent w X ∧
      11 * ent w X < 6 * ent w (fun i => X i + 3 • D i) := by
  obtain ⟨w, X₀, D₀, hw, h1, h2, hpos, hstrict⟩ := four_ap_lower_ge_eleven_zmod hp
  have hinj : Function.Injective (coordZero p n) := coordZero_injective hn
  have hX : ent w (fun i => coordZero p n (X₀ i)) = ent w X₀ :=
    ent_comp_injective w X₀ hinj
  have hA1 : ent w (fun i => coordZero p n (X₀ i) + coordZero p n (D₀ i)) =
      ent w (fun i => X₀ i + D₀ i) :=
    (congrArg (ent w) (funext (fun i => (coordZero_add p n (X₀ i) (D₀ i)).symm))).trans
      (ent_comp_injective w (fun i => X₀ i + D₀ i) hinj)
  have hA2 : ent w (fun i => coordZero p n (X₀ i) + 2 • coordZero p n (D₀ i)) =
      ent w (fun i => X₀ i + 2 • D₀ i) :=
    (congrArg (ent w) (funext (fun i => by rw [← coordZero_nsmul, ← coordZero_add]))).trans
      (ent_comp_injective w (fun i => X₀ i + 2 • D₀ i) hinj)
  have hA3 : ent w (fun i => coordZero p n (X₀ i) + 3 • coordZero p n (D₀ i)) =
      ent w (fun i => X₀ i + 3 • D₀ i) :=
    (congrArg (ent w) (funext (fun i => by rw [← coordZero_nsmul, ← coordZero_add]))).trans
      (ent_comp_injective w (fun i => X₀ i + 3 • D₀ i) hinj)
  refine ⟨w, fun i => coordZero p n (X₀ i), fun i => coordZero p n (D₀ i), hw, ?_, ?_, ?_, ?_⟩
  · exact hA1.trans (h1.trans hX.symm)
  · exact hA2.trans (h2.trans hX.symm)
  · exact lt_of_lt_of_eq hpos hX.symm
  · exact (congrArg (11 * ·) hX).trans_lt (hstrict.trans_eq (congrArg (6 * ·) hA3.symm))

end NonHarmonicPrimes

end

end FourAP
