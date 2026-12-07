import FourAP.SubrankFive.CertificateFive
import Mathlib.Analysis.Subadditive
import Mathlib.Order.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Logic.Relation

set_option autoImplicit false

/-!
# Foundations for Unconditional AVZ Theorem 3: Hypergraph Subrank, Pruning, Behrend Sets, and Types

Formalizes:
1. Hypergraph induced matchings, Kronecker powers, combinatorial & asymptotic subrank, `sSup`
   fidelity/attainment (`A2`), and the Fekete limit `hypergraphSubrank_tendsto_asympHypergraphSubrank`.
2. Connected-component transversal pruning (`CVZ Prop. 3.2.2`) via `Relation.EqvGen`: any
   coordinatewise product filter `Ψ' ⊆ Φ` contains an induced matching `D` with
   `|Ψ'| ≤ |D| + |C|` where `C` is the set of ordered colliding pairs in `Ψ'`.
3. Fixed-dimension `L` Behrend `m`-average-free subsets of `{0, ..., (m * d)^L - 1}` via
   `Behrend.sphere` and `Behrend.map (m * d)`.
4. Method of types (`typeClass N t`): exact multinomial cardinality, upper and lower exponential
   entropy bounds in `entBits`, empirical `N`-type approximation `approxType` / `approxProb`,
   and the uniform compactness coupling-perturbation lemma via `IsCompact.exists_isMinOn`.
-/

namespace FourAP

open scoped BigOperators Topology Nat

/-! ## Section 1: Hypergraph Subrank, `sSup` Fidelity (`A2`), and Fekete Limit -/

/-- Induced matching in a `k`-partite hypergraph `Φ` (AVZ §1.1, `arXiv:1905.03148v1` lines 505–515). -/
def IsInducedMatching {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ Ψ : Finset (∀ j, V j)) : Prop :=
  Ψ ⊆ Φ ∧
  (∀ a ∈ Φ, (∀ j : Fin k, ∃ b ∈ Ψ, b j = a j) → a ∈ Ψ) ∧
  (∀ a ∈ Ψ, ∀ b ∈ Ψ, a ≠ b → ∀ j : Fin k, a j ≠ b j)

/-- `m`-fold Kronecker power `Φ^{⊠ m}` of a `k`-graph (AVZ §1.1, lines 521–525). -/
def hypergraphKronPow {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (m : ℕ) : Finset (∀ j : Fin k, Fin m → V j) :=
  Finset.univ.filter (fun X => ∀ r : Fin m, (fun j => X j r) ∈ Φ)

/-- Combinatorial subrank `Q(Φ)`: maximum cardinality of an induced matching in `Φ` (AVZ line 514). -/
noncomputable def hypergraphSubrank {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) : ℕ :=
  sSup {s : ℕ | ∃ Ψ : Finset (∀ j, V j), IsInducedMatching Φ Ψ ∧ Ψ.card = s}

/-- Asymptotic induced matching number `Q̃(Φ) = sup_{m ≥ 1} Q(Φ^{⊠ m})^{1/m}` (AVZ lines 529–531). -/
noncomputable def asympHypergraphSubrank {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) : ℝ :=
  sSup ((fun m : ℕ => (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹) '' Set.Ici 1)

/-- Fidelity lemma (`A2`): the induced-matching size set of any finite `k`-graph is bounded above. -/
theorem hypergraphSubrank_bddAbove {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) :
    BddAbove {s : ℕ | ∃ Ψ : Finset (∀ j, V j), IsInducedMatching Φ Ψ ∧ Ψ.card = s} :=
  ⟨Φ.card, fun _ ⟨_, hΨ, hs⟩ => hs ▸ Finset.card_le_card hΨ.1⟩

private lemma hypergraphSubrank_set_nonempty {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) :
    {s : ℕ | ∃ Ψ : Finset (∀ j, V j), IsInducedMatching Φ Ψ ∧ Ψ.card = s}.Nonempty := by
  by_cases hk : 0 < k
  · refine ⟨0, ∅, ⟨Finset.empty_subset _, ?_, ?_⟩, Finset.card_empty⟩
    · intro a _ hall
      rcases hall ⟨0, hk⟩ with ⟨_, hb, _⟩
      simp at hb
    · intro _ ha
      simp at ha
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨Φ.card, Φ, ⟨Finset.Subset.refl _, fun a ha _ => ha, ?_⟩, rfl⟩
    intro a _ b _ hne
    exfalso
    apply hne
    funext j
    exact Fin.elim0 j

/-- Attainment lemma (`A2`): `hypergraphSubrank Φ` is attained by an induced matching `Ψ ⊆ Φ`. -/
theorem exists_isInducedMatching_card_eq_hypergraphSubrank {k : ℕ} {V : Fin k → Type}
    [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) :
    ∃ Ψ : Finset (∀ j, V j), IsInducedMatching Φ Ψ ∧ Ψ.card = hypergraphSubrank Φ :=
  Nat.sSup_mem (hypergraphSubrank_set_nonempty Φ) (hypergraphSubrank_bddAbove Φ)

lemma card_le_hypergraphSubrank_of_isInducedMatching {k : ℕ} {V : Fin k → Type}
    [∀ j, DecidableEq (V j)] {Φ Ψ : Finset (∀ j, V j)} (hΨ : IsInducedMatching Φ Ψ) :
    Ψ.card ≤ hypergraphSubrank Φ :=
  le_csSup (hypergraphSubrank_bddAbove Φ) ⟨Ψ, hΨ, rfl⟩

lemma hypergraphSubrank_le_card {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) :
    hypergraphSubrank Φ ≤ Φ.card := by
  obtain ⟨Ψ, hΨ, hcard⟩ := exists_isInducedMatching_card_eq_hypergraphSubrank Φ
  exact hcard ▸ Finset.card_le_card hΨ.1

private lemma card_hypergraphKronPow_le {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) (m : ℕ) :
    (hypergraphKronPow Φ m).card ≤ Φ.card ^ m := by
  let f : hypergraphKronPow Φ m → (Fin m → Φ) := fun X r =>
    ⟨fun j => X.1 j r, (Finset.mem_filter.mp X.2).2 r⟩
  have hinj : Function.Injective f := by
    intro X₁ X₂ hf
    apply Subtype.ext
    funext j r
    have hr := congrFun hf r
    exact congrFun (congrArg Subtype.val hr) j
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using hcard

/-- Fidelity lemma (`A2`): the root set defining `asympHypergraphSubrank Φ` is bounded above. -/
theorem asympHypergraphSubrank_bddAbove {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) :
    BddAbove ((fun m : ℕ =>
      (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹) '' Set.Ici 1) := by
  refine ⟨(Φ.card : ℝ), ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hle_nat : hypergraphSubrank (hypergraphKronPow Φ m) ≤ Φ.card ^ m :=
    (hypergraphSubrank_le_card _).trans (card_hypergraphKronPow_le Φ m)
  have hle_real : (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ≤ (Φ.card : ℝ) ^ m := by
    exact_mod_cast hle_nat
  calc (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹
      ≤ ((Φ.card : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle_real (inv_nonneg.mpr (le_of_lt hm_pos))
    _ = ((Φ.card : ℝ) ^ (m : ℝ)) ^ (m : ℝ)⁻¹ := by rw [Real.rpow_natCast]
    _ = (Φ.card : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hm_ne, Real.rpow_one]

lemma one_le_hypergraphSubrank_kronPow {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} (hΦ : Φ.Nonempty) (m : ℕ) :
    1 ≤ hypergraphSubrank (hypergraphKronPow Φ m) := by
  rcases hΦ with ⟨a₀, ha₀⟩
  let c₀ : ∀ j : Fin k, Fin m → V j := fun j _ => a₀ j
  have hc₀_mem : c₀ ∈ hypergraphKronPow Φ m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ha₀⟩
  have hmatch : IsInducedMatching (hypergraphKronPow Φ m) {c₀} := by
    refine ⟨Finset.singleton_subset_iff.mpr hc₀_mem, ?_, ?_⟩
    · intro X _ hall
      rw [Finset.mem_singleton]
      funext j r
      rcases hall j with ⟨Y, hY, hYj⟩
      rw [Finset.mem_singleton] at hY
      rw [← hYj, hY]
    · intro X hX Y hY hne
      rw [Finset.mem_singleton] at hX hY
      exact (hne (hX.trans hY.symm)).elim
  simpa using card_le_hypergraphSubrank_of_isInducedMatching hmatch

lemma one_le_asympHypergraphSubrank {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} (hΦ : Φ.Nonempty) :
    1 ≤ asympHypergraphSubrank Φ := by
  have hmem : ((hypergraphSubrank (hypergraphKronPow Φ 1) : ℝ) ^ (1 : ℝ)⁻¹) ∈
      (fun m : ℕ => (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹) ''
        Set.Ici 1 := ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
  have h1 : (1 : ℝ) ≤ (hypergraphSubrank (hypergraphKronPow Φ 1) : ℝ) ^ (1 : ℝ)⁻¹ := by
    rw [inv_one, Real.rpow_one]
    exact_mod_cast one_le_hypergraphSubrank_kronPow hΦ 1
  exact h1.trans (le_csSup (asympHypergraphSubrank_bddAbove Φ) hmem)

private def concatKron {k m n : ℕ} {V : Fin k → Type}
    (X : ∀ j : Fin k, Fin m → V j) (Y : ∀ j : Fin k, Fin n → V j) :
    ∀ j : Fin k, Fin (m + n) → V j :=
  fun j r => if h : r.1 < m then X j ⟨r.1, h⟩ else Y j ⟨r.1 - m, by omega⟩

private lemma hypergraphSubrank_kronPow_supermul {k : ℕ} {V : Fin k → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (m n : ℕ) :
    hypergraphSubrank (hypergraphKronPow Φ m) * hypergraphSubrank (hypergraphKronPow Φ n) ≤
      hypergraphSubrank (hypergraphKronPow Φ (m + n)) := by
  obtain ⟨Ψ₁, hΨ₁, hc₁⟩ := exists_isInducedMatching_card_eq_hypergraphSubrank (hypergraphKronPow Φ m)
  obtain ⟨Ψ₂, hΨ₂, hc₂⟩ := exists_isInducedMatching_card_eq_hypergraphSubrank (hypergraphKronPow Φ n)
  have hconcat_inj : Function.Injective
      (fun xy : (∀ j, Fin m → V j) × (∀ j, Fin n → V j) => concatKron xy.1 xy.2) := by
    intro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ h
    apply Prod.ext
    · funext j r
      have hr := congrFun (congrFun h j) ⟨r.1, by omega⟩
      simpa [concatKron, r.2] using hr
    · funext j r
      have hr := congrFun (congrFun h j) ⟨m + r.1, by omega⟩
      have hnot : ¬ (m + r.1 < m) := by omega
      have hsub : m + r.1 - m = r.1 := by omega
      simpa [concatKron, hnot, hsub] using hr
  let emb : ((∀ j, Fin m → V j) × (∀ j, Fin n → V j)) ↪ (∀ j, Fin (m + n) → V j) :=
    ⟨fun xy => concatKron xy.1 xy.2, hconcat_inj⟩
  let Ψ := (Ψ₁ ×ˢ Ψ₂).map emb
  have hΨ_match : IsInducedMatching (hypergraphKronPow Φ (m + n)) Ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro Z hZ
      rcases Finset.mem_map.mp hZ with ⟨⟨X, Y⟩, hXY, rfl⟩
      rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
      have hX_phi := (Finset.mem_filter.mp (hΨ₁.1 hX)).2
      have hY_phi := (Finset.mem_filter.mp (hΨ₂.1 hY)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      by_cases hr : r.1 < m
      · simpa [emb, concatKron, hr] using hX_phi ⟨r.1, hr⟩
      · simpa [emb, concatKron, hr] using hY_phi ⟨r.1 - m, by omega⟩
    · intro Z hZ hall
      let Z₁ : ∀ j : Fin k, Fin m → V j := fun j r => Z j ⟨r.1, by omega⟩
      let Z₂ : ∀ j : Fin k, Fin n → V j := fun j r => Z j ⟨m + r.1, by omega⟩
      have hZ_phi := (Finset.mem_filter.mp hZ).2
      have hZ₁_kron : Z₁ ∈ hypergraphKronPow Φ m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hZ_phi ⟨r.1, by omega⟩⟩
      have hZ₂_kron : Z₂ ∈ hypergraphKronPow Φ n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hZ_phi ⟨m + r.1, by omega⟩⟩
      have hZ₁_mem : Z₁ ∈ Ψ₁ := by
        refine hΨ₁.2.1 Z₁ hZ₁_kron fun j => ?_
        rcases hall j with ⟨W, hW, hWj⟩
        rcases Finset.mem_map.mp hW with ⟨⟨X, Y⟩, hXY, rfl⟩
        refine ⟨X, (Finset.mem_product.mp hXY).1, ?_⟩
        funext r
        have hr := congrFun hWj ⟨r.1, by omega⟩
        simpa [Z₁, emb, concatKron, r.2] using hr
      have hZ₂_mem : Z₂ ∈ Ψ₂ := by
        refine hΨ₂.2.1 Z₂ hZ₂_kron fun j => ?_
        rcases hall j with ⟨W, hW, hWj⟩
        rcases Finset.mem_map.mp hW with ⟨⟨X, Y⟩, hXY, rfl⟩
        refine ⟨Y, (Finset.mem_product.mp hXY).2, ?_⟩
        funext r
        have hr := congrFun hWj ⟨m + r.1, by omega⟩
        have hnot : ¬ (m + r.1 < m) := by omega
        have hsub : m + r.1 - m = r.1 := by omega
        simpa [Z₂, emb, concatKron, hnot, hsub] using hr
      have hZ_eq : emb (Z₁, Z₂) = Z := by
        funext j r
        by_cases hr : r.1 < m
        · simp [emb, concatKron, Z₁, hr]
        · have hadd : m + (r.1 - m) = r.1 := by omega
          simp [emb, concatKron, Z₂, hr, hadd]
      exact Finset.mem_map.mpr ⟨(Z₁, Z₂), Finset.mem_product.mpr ⟨hZ₁_mem, hZ₂_mem⟩, hZ_eq⟩
    · intro Z₁ hZ₁ Z₂ hZ₂ hne j
      rcases Finset.mem_map.mp hZ₁ with ⟨⟨X₁, Y₁⟩, hXY₁, rfl⟩
      rcases Finset.mem_map.mp hZ₂ with ⟨⟨X₂, Y₂⟩, hXY₂, rfl⟩
      rcases Finset.mem_product.mp hXY₁ with ⟨hX₁, hY₁⟩
      rcases Finset.mem_product.mp hXY₂ with ⟨hX₂, hY₂⟩
      by_cases hXeq : X₁ = X₂
      · have hYne : Y₁ ≠ Y₂ := fun hYeq => hne (by rw [hXeq, hYeq])
        have hj := hΨ₂.2.2 Y₁ hY₁ Y₂ hY₂ hYne j
        intro heq
        apply hj
        funext r
        have hr := congrFun heq ⟨m + r.1, by omega⟩
        have hnot : ¬ (m + r.1 < m) := by omega
        have hsub : m + r.1 - m = r.1 := by omega
        simpa [emb, concatKron, hnot, hsub] using hr
      · have hj := hΨ₁.2.2 X₁ hX₁ X₂ hX₂ hXeq j
        intro heq
        apply hj
        funext r
        have hr := congrFun heq ⟨r.1, by omega⟩
        simpa [emb, concatKron, r.2] using hr
  have hle := card_le_hypergraphSubrank_of_isInducedMatching hΨ_match
  rwa [Finset.card_map, Finset.card_product, hc₁, hc₂] at hle

/-- Fekete limit equality `lim_{m → ∞} Q(Φ^{⊠ m})^{1/m} = Q̃(Φ)` for nonempty `Φ` (AVZ lines 529–531). -/
theorem hypergraphSubrank_tendsto_asympHypergraphSubrank
    {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (hΦ : Φ.Nonempty) :
    Filter.Tendsto
      (fun m : ℕ => (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds (asympHypergraphSubrank Φ)) := by
  let q : ℕ → ℝ := fun m => (hypergraphSubrank (hypergraphKronPow Φ m) : ℝ)
  let u : ℕ → ℝ := fun m => (q m)⁻¹
  have hq_ge1 : ∀ m : ℕ, 1 ≤ q m := fun m => by
    dsimp [q]
    exact_mod_cast one_le_hypergraphSubrank_kronPow hΦ m
  have hq_pos : ∀ m : ℕ, 0 < q m := fun m => lt_of_lt_of_le zero_lt_one (hq_ge1 m)
  have hu_nonneg : ∀ m : ℕ, 0 ≤ u m := fun m => inv_nonneg.mpr (le_of_lt (hq_pos m))
  have hsub : Submultiplicative u := by
    intro m n
    have hmul_nat := hypergraphSubrank_kronPow_supermul Φ m n
    have hmul_real : q m * q n ≤ q (m + n) := by
      dsimp [q]
      exact_mod_cast hmul_nat
    dsimp [u]
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (hq_pos m) (hq_pos n)) hmul_real
  have htend_u : Filter.Tendsto (fun m : ℕ => (u m) ^ (m : ℝ)⁻¹) Filter.atTop (nhds hsub.lim) :=
    hsub.tendsto_lim hu_nonneg
  have hcard_pos : 0 < (Φ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΦ)
  have hlim_lb : (Φ.card : ℝ)⁻¹ ≤ hsub.lim := by
    refine le_csInf ⟨u 1 ^ (1 : ℝ)⁻¹, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm_ge1 : 1 ≤ m := hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hqm_le : q m ≤ (Φ.card : ℝ) ^ m := by
      dsimp [q]
      exact_mod_cast (hypergraphSubrank_le_card _).trans (card_hypergraphKronPow_le Φ m)
    have hum_ge : ((Φ.card : ℝ) ^ m)⁻¹ ≤ u m :=
      inv_anti₀ (hq_pos m) hqm_le
    calc (Φ.card : ℝ)⁻¹
        = (((Φ.card : ℝ)⁻¹) ^ (m : ℝ)) ^ (m : ℝ)⁻¹ := by
          rw [← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hcard_pos)),
              mul_inv_cancel₀ hm_ne, Real.rpow_one]
      _ = (((Φ.card : ℝ) ^ m)⁻¹) ^ (m : ℝ)⁻¹ := by
          rw [Real.rpow_natCast, inv_pow]
      _ ≤ (u m) ^ (m : ℝ)⁻¹ :=
          Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hcard_pos) m))
            hum_ge (inv_nonneg.mpr (le_of_lt hm_pos))
  have hlim_pos : 0 < hsub.lim := lt_of_lt_of_le (inv_pos.mpr hcard_pos) hlim_lb
  have htend_inv :
      Filter.Tendsto (fun m : ℕ => ((u m) ^ (m : ℝ)⁻¹)⁻¹) Filter.atTop (nhds (hsub.lim)⁻¹) :=
    htend_u.inv₀ (ne_of_gt hlim_pos)
  have hcongr : (fun m : ℕ => ((u m) ^ (m : ℝ)⁻¹)⁻¹) = fun m : ℕ => (q m) ^ (m : ℝ)⁻¹ := by
    funext m
    rw [← Real.inv_rpow (hu_nonneg m), inv_inv]
  rw [hcongr] at htend_inv
  have heq_lim : (hsub.lim)⁻¹ = asympHypergraphSubrank Φ := by
    apply le_antisymm
    · refine le_of_tendsto htend_inv ?_
      refine (Filter.eventually_ge_atTop 1).mono fun m hm => ?_
      exact le_csSup (asympHypergraphSubrank_bddAbove Φ) ⟨m, hm, rfl⟩
    · refine csSup_le ⟨(q 1) ^ (1 : ℝ)⁻¹, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨m, hm, rfl⟩
      have hm_ge1 : 1 ≤ m := hm
      have hm_ne : m ≠ 0 := by omega
      have hle := hsub.lim_le_rpow hu_nonneg hm_ne
      have hinv := inv_anti₀ hlim_pos hle
      rwa [← Real.inv_rpow (hu_nonneg m), inv_inv] at hinv
  rwa [← heq_lim]

/-! ## Section 2: `Relation.EqvGen` Connected-Component Transversal & Pruning (`CVZ Prop. 3.2.2`) -/

section ConnectedComponentPruning

private lemma eqvGen_insert_imp {α : Type*} (r : α → α → Prop) (u v : α) {x y : α}
    (h : Relation.EqvGen (fun a b => (a = u ∧ b = v) ∨ r a b) x y) :
    Relation.EqvGen r x y ∨
      (Relation.EqvGen r x u ∧ Relation.EqvGen r v y) ∨
      (Relation.EqvGen r x v ∧ Relation.EqvGen r u y) := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨rfl, rfl⟩ | hr
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
    · exact Or.inl (Relation.EqvGen.rel a b hr)
  | refl a =>
    exact Or.inl (Relation.EqvGen.refl a)
  | symm a b _ ih =>
    rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Relation.EqvGen.symm _ _ h)
    · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
    · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
    · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
    · rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ h1b h2⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a h2b)
      · exact Or.inr (Or.inr ⟨h1a, h2b⟩)

/-- Every finite graph `(S, C)` has a connected-component partial transversal `D ⊆ S` (at most one
    vertex per connected component of `(S, C)`) with `S.card ≤ D.card + C.card`. -/
lemma exists_rep_subset_card_add_ge {α : Type*} [DecidableEq α]
    (S : Finset α) (C : Finset (α × α)) :
    ∃ D ⊆ S, S.card ≤ D.card + C.card ∧
      ∀ x ∈ D, ∀ y ∈ D, Relation.EqvGen (fun a b => (a, b) ∈ C) x y → x = y := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    have hemp : ∀ x y : α, Relation.EqvGen (fun a b => (a, b) ∈ (∅ : Finset (α × α))) x y → x = y := by
      intro x y h
      induction h with
      | rel a b hab => simp at hab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact ⟨S, Finset.Subset.refl _, by simp, fun x _ y _ h => hemp x y h⟩
  | @insert uv C huv ih =>
    rcases uv with ⟨u, v⟩
    rcases ih with ⟨D, hDS, hcard, hrep⟩
    let r : α → α → Prop := fun a b => (a, b) ∈ C
    have hstep : ∀ {x y : α},
        Relation.EqvGen (fun a b => (a, b) ∈ insert (u, v) C) x y →
        Relation.EqvGen r x y ∨
          (Relation.EqvGen r x u ∧ Relation.EqvGen r v y) ∨
          (Relation.EqvGen r x v ∧ Relation.EqvGen r u y) := by
      intro x y h
      apply eqvGen_insert_imp r u v
      induction h with
      | rel a b hab =>
        rw [Finset.mem_insert, Prod.mk.injEq] at hab
        exact Relation.EqvGen.rel a b hab
      | refl a => exact Relation.EqvGen.refl a
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    by_cases hv : ∃ y₀ ∈ D, Relation.EqvGen r y₀ v
    · rcases hv with ⟨y₀, hy₀D, hy₀v⟩
      refine ⟨D.erase y₀, (Finset.erase_subset y₀ D).trans hDS, ?_, ?_⟩
      · have h1 : D.card = (D.erase y₀).card + 1 := (Finset.card_erase_add_one hy₀D).symm
        rw [Finset.card_insert_of_notMem huv]
        omega
      · intro x hx y hy hxy
        have hxD : x ∈ D := Finset.mem_of_mem_erase hx
        have hyD : y ∈ D := Finset.mem_of_mem_erase hy
        have hxne : x ≠ y₀ := Finset.ne_of_mem_erase hx
        have hyne : y ≠ y₀ := Finset.ne_of_mem_erase hy
        rcases hstep hxy with h | ⟨_, hvy⟩ | ⟨hxv, _⟩
        · exact hrep x hxD y hyD h
        · exfalso
          exact hyne (hrep y hyD y₀ hy₀D
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hvy)
              (Relation.EqvGen.symm _ _ hy₀v)))
        · exfalso
          exact hxne (hrep x hxD y₀ hy₀D
            (Relation.EqvGen.trans _ _ _ hxv (Relation.EqvGen.symm _ _ hy₀v)))
    · refine ⟨D, hDS, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem huv]
        omega
      · intro x hx y hy hxy
        rcases hstep hxy with h | ⟨_, hvy⟩ | ⟨hxv, _⟩
        · exact hrep x hx y hy h
        · exact (hv ⟨y, hy, Relation.EqvGen.symm _ _ hvy⟩).elim
        · exact (hv ⟨x, hx, hxv⟩).elim

/-- Connected-component pruning on a coordinatewise product filter (`CVZ Prop. 3.2.2`):
    if `Ψ' = Φ.filter (fun a => ∀ j, U j (a j))` and `C` is the set of ordered colliding pairs
    in `Ψ'`, then there exists an induced matching `D ⊆ Ψ'` in `Φ` with `Ψ'.card ≤ D.card + C.card`. -/
theorem exists_isInducedMatching_of_coord_filter
    {k : ℕ} (hk : 0 < k) {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (U : ∀ j : Fin k, V j → Prop) [∀ j, DecidablePred (U j)] :
    let Ψ' := Φ.filter (fun a => ∀ j : Fin k, U j (a j))
    let C := (Ψ' ×ˢ Ψ').filter (fun ab => ab.1 ≠ ab.2 ∧ ∃ j : Fin k, ab.1 j = ab.2 j)
    ∃ D ⊆ Ψ', IsInducedMatching Φ D ∧ Ψ'.card ≤ D.card + C.card := by
  intro Ψ' C
  obtain ⟨D, hDΨ', hcard, hrep⟩ := exists_rep_subset_card_add_ge Ψ' C
  refine ⟨D, hDΨ', ⟨hDΨ'.trans (Finset.filter_subset _ _), ?_, ?_⟩, hcard⟩
  · intro a haΦ hall
    have haΨ' : a ∈ Ψ' := by
      refine Finset.mem_filter.mpr ⟨haΦ, fun j => ?_⟩
      rcases hall j with ⟨b, hbD, hbj⟩
      have hbU := (Finset.mem_filter.mp (hDΨ' hbD)).2 j
      rwa [hbj] at hbU
    have heqv_of_agree : ∀ j : Fin k, ∀ b ∈ D, b j = a j →
        Relation.EqvGen (fun x y => (x, y) ∈ C) a b := by
      intro j b hbD hbj
      by_cases hab : a = b
      · subst hab
        exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.rel a b ?_
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haΨ', hDΨ' hbD⟩, hab, ⟨j, hbj.symm⟩⟩
    let j₀ : Fin k := ⟨0, hk⟩
    rcases hall j₀ with ⟨b₀, hb₀D, hb₀j₀⟩
    have ha_eq_b₀ : a = b₀ := by
      funext j
      rcases hall j with ⟨bj, hbjD, hbjj⟩
      have heqv_j : Relation.EqvGen (fun x y => (x, y) ∈ C) bj b₀ :=
        Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (heqv_of_agree j bj hbjD hbjj))
          (heqv_of_agree j₀ b₀ hb₀D hb₀j₀)
      have hbj_eq : bj = b₀ := hrep bj hbjD b₀ hb₀D heqv_j
      rw [← hbjj, hbj_eq]
    rwa [ha_eq_b₀]
  · intro a ha b hb hne j hj
    have habC : (a, b) ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hDΨ' ha, hDΨ' hb⟩, hne, ⟨j, hj⟩⟩
    exact hne (hrep a ha b hb (Relation.EqvGen.rel a b habC))

end ConnectedComponentPruning

/-! ## Section 3: Fixed-Dimension `L` Behrend `m`-Average-Free Sets -/

section BehrendAvgFree

private lemma behrend_map_lt_pow {L B : ℕ} {a : Fin L → ℕ}
    (ha : ∀ i : Fin L, a i < B) :
    Behrend.map B a < B ^ L := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Behrend.map_succ']
    have hrec : Behrend.map B (a ∘ Fin.succ) < B ^ L := ih fun i => ha i.succ
    have h0 : a 0 < B := ha 0
    have hstep : Behrend.map B (a ∘ Fin.succ) + 1 ≤ B ^ L := hrec
    calc a 0 + Behrend.map B (a ∘ Fin.succ) * B
        < B + Behrend.map B (a ∘ Fin.succ) * B := Nat.add_lt_add_right h0 _
      _ = (Behrend.map B (a ∘ Fin.succ) + 1) * B := by ring
      _ ≤ B ^ L * B := Nat.mul_le_mul_right B hstep
      _ = B ^ (L + 1) := by rw [pow_succ]

private lemma behrend_sphere_avgFree {m L d R : ℕ}
    {v : Fin m → (Fin L → ℕ)} {y : Fin L → ℕ}
    (hv : ∀ r : Fin m, v r ∈ Behrend.sphere L d R) (hy : y ∈ Behrend.sphere L d R)
    (havg : (∑ r : Fin m, v r) = m • y) :
    ∀ r : Fin m, v r = y := by
  have hv_sq : ∀ r : Fin m, (∑ i : Fin L, ((v r i : ℤ) ^ 2)) = (R : ℤ) := by
    intro r
    have hnat : (∑ i : Fin L, v r i ^ 2) = R := (Finset.mem_filter.mp (hv r)).2
    exact_mod_cast hnat
  have hy_sq : (∑ i : Fin L, ((y i : ℤ) ^ 2)) = (R : ℤ) := by
    have hnat : (∑ i : Fin L, y i ^ 2) = R := (Finset.mem_filter.mp hy).2
    exact_mod_cast hnat
  have hsum_i : ∀ i : Fin L, (∑ r : Fin m, (v r i : ℤ)) = (m : ℤ) * (y i : ℤ) := by
    intro i
    have hnat : (∑ r : Fin m, v r i) = m * y i := by
      have hi := congrFun havg i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact_mod_cast hnat
  have hzero : (∑ r : Fin m, ∑ i : Fin L, ((v r i : ℤ) - (y i : ℤ)) ^ 2) = 0 := by
    have hexp :
        (∑ r : Fin m, ∑ i : Fin L, ((v r i : ℤ) - (y i : ℤ)) ^ 2) =
          (∑ r : Fin m, ∑ i : Fin L, (v r i : ℤ) ^ 2) -
          2 * (∑ i : Fin L, (y i : ℤ) * (∑ r : Fin m, (v r i : ℤ))) +
          (∑ _r : Fin m, ∑ i : Fin L, (y i : ℤ) ^ 2) := by
      have h1 : ∀ r : Fin m,
          (∑ i : Fin L, ((v r i : ℤ) - (y i : ℤ)) ^ 2) =
            (∑ i : Fin L, (v r i : ℤ) ^ 2) -
            (∑ i : Fin L, 2 * (y i : ℤ) * (v r i : ℤ)) +
            (∑ i : Fin L, (y i : ℤ) ^ 2) := by
        intro r
        have hterm : ∀ i : Fin L,
            ((v r i : ℤ) - (y i : ℤ)) ^ 2 =
              (v r i : ℤ) ^ 2 - 2 * (y i : ℤ) * (v r i : ℤ) + (y i : ℤ) ^ 2 := fun i => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 2
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hexp]
    simp_rw [hv_sq, hy_sq, hsum_i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmid :
        (∑ i : Fin L, (y i : ℤ) * ((m : ℤ) * (y i : ℤ))) = (m : ℤ) * (R : ℤ) := by
      have hrw : ∀ i : Fin L, (y i : ℤ) * ((m : ℤ) * (y i : ℤ)) = (m : ℤ) * (y i : ℤ) ^ 2 :=
        fun i => by ring
      simp_rw [hrw, ← Finset.mul_sum, hy_sq]
    rw [hmid]
    ring
  intro r
  funext i
  have hr0 : (∑ j : Fin L, ((v r j : ℤ) - (y j : ℤ)) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hzero r (Finset.mem_univ r)
  have hi0 : ((v r i : ℤ) - (y i : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hr0 i (Finset.mem_univ i)
  have hsub0 : (v r i : ℤ) - (y i : ℤ) = 0 := sq_eq_zero_iff.mp hi0
  exact_mod_cast sub_eq_zero.mp hsub0

/-- Fixed-dimension `L` Behrend `m`-average-free set in `{0, ..., (m * d)^L - 1}` of cardinality
    at least `d^L / (L * d^2)`. -/
theorem exists_avgFree_finset {m L d : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset ℕ,
      (∀ b ∈ S, b < (m * d) ^ L) ∧
      ((d : ℝ) ^ L / ((L : ℝ) * (d : ℝ) ^ 2) ≤ (S.card : ℝ)) ∧
      (∀ (f : Fin m → ℕ) (y : ℕ), (∀ r : Fin m, f r ∈ S) → y ∈ S →
        (∑ r : Fin m, f r) = m * y → ∀ r : Fin m, f r = y) := by
  obtain ⟨R, hR⟩ := Behrend.exists_large_sphere L d
  let B : ℕ := m * d
  have hmd_ge : d ≤ B := Nat.le_mul_of_pos_left d hm
  let S : Finset ℕ := (Behrend.sphere L d R).image (Behrend.map B)
  have hmap_inj : Set.InjOn (Behrend.map B) (Behrend.sphere L d R : Set (Fin L → ℕ)) := by
    refine (Behrend.map_injOn (d := B)).mono fun x hx => ?_
    intro i
    exact lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i) hmd_ge
  refine ⟨S, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    refine behrend_map_lt_pow fun i => ?_
    exact lt_of_lt_of_le (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i) hmd_ge
  · have hcard : S.card = (Behrend.sphere L d R).card := Finset.card_image_of_injOn hmap_inj
    rw [hcard]
    simpa [Nat.cast_pow, Nat.cast_mul] using hR
  · intro f y hf hy hsum
    have hex_v : ∀ r : Fin m, ∃ v : Fin L → ℕ, v ∈ Behrend.sphere L d R ∧ Behrend.map B v = f r :=
      fun r => Finset.mem_image.mp (hf r)
    choose v hv_mem hv_eq using hex_v
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀_mem, hy₀_eq⟩
    have hsum_lt : ∀ i : Fin L, (∑ r : Fin m, v r) i < B := by
      intro i
      rw [Finset.sum_apply]
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      calc (∑ r : Fin m, v r i)
          < ∑ _r : Fin m, d := Finset.sum_lt_sum_of_nonempty hne fun r _ =>
            Behrend.mem_box.mp (Behrend.sphere_subset_box (hv_mem r)) i
        _ = m * d := by simp [Finset.sum_const, smul_eq_mul]
    have hmul_lt : ∀ i : Fin L, (m • y₀) i < B := by
      intro i
      simpa [Pi.smul_apply, smul_eq_mul] using
        Nat.mul_lt_mul_of_pos_left (Behrend.mem_box.mp (Behrend.sphere_subset_box hy₀_mem) i) hm
    have hmap_eq : Behrend.map B (∑ r : Fin m, v r) = Behrend.map B (m • y₀) := by
      rw [map_sum, map_nsmul, smul_eq_mul]
      simpa [hv_eq, hy₀_eq] using hsum
    have hvec_eq : (∑ r : Fin m, v r) = m • y₀ :=
      Behrend.map_injOn hsum_lt hmul_lt hmap_eq
    have hv_eq_y₀ := behrend_sphere_avgFree hv_mem hy₀_mem hvec_eq
    intro r
    rw [← hv_eq r, hv_eq_y₀ r, hy₀_eq]

end BehrendAvgFree

/-! ## Section 4: Method of Types (`typeClass`, Multinomial Mode, `approxType`, Compactness) -/

section MethodOfTypes

/-- Cardinality upper bound for Shannon entropy on any finite type: `ent p id ≤ log |Ω|`. -/
lemma ent_id_le_log_card_univ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : Ω → ℝ} (hp : IsProb p) :
    ent p id ≤ Real.log (Fintype.card Ω : ℝ) := by
  have hcard_pos : 0 < Fintype.card Ω := by
    by_contra h0
    have hemp : Fintype.card Ω = 0 := by omega
    have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hemp
    have h1 := hp.sum_eq_one
    simp at h1
  have hN_pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hN_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hN_pos
  rw [ent_id_eq_sum]
  have hsplit : Real.log (Fintype.card Ω : ℝ) = ∑ ω : Ω, p ω * Real.log (Fintype.card Ω : ℝ) := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hterm : ∀ ω : Ω,
      Real.negMulLog (p ω) - p ω * Real.log (Fintype.card Ω : ℝ) ≤
        (1 : ℝ) / (Fintype.card Ω : ℝ) - p ω := by
    intro ω
    rcases eq_or_lt_of_le (hp.nonneg ω) with h0 | hpos
    · simp only [← h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hN_pos) hpos)
      have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have heq : Real.negMulLog (p ω) - p ω * Real.log (Fintype.card Ω : ℝ) =
          p ω * Real.log (((1 : ℝ) / (Fintype.card Ω : ℝ)) / p ω) := by
        simp only [Real.negMulLog]
        rw [Real.log_div (ne_of_gt (div_pos one_pos hN_pos)) (ne_of_gt hpos),
            one_div, Real.log_inv]
        ring
      have hrhs : p ω * (((1 : ℝ) / (Fintype.card Ω : ℝ)) / p ω - 1) =
          (1 : ℝ) / (Fintype.card Ω : ℝ) - p ω := by
        have hne : p ω ≠ 0 := ne_of_gt hpos
        field_simp [hne]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hterm ω)
  have hrhs : (∑ ω : Ω, ((1 : ℝ) / (Fintype.card Ω : ℝ) - p ω)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hp.sum_eq_one, nsmul_eq_mul]
    field_simp [hN_ne]
    ring
  rw [Finset.sum_sub_distrib, ← hsplit, hrhs] at hsum
  linarith

lemma entBits_id_le_logb_card_univ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p : Ω → ℝ} (hp : IsProb p) :
    entBits p id ≤ Real.logb 2 (Fintype.card Ω : ℝ) := by
  unfold entBits Real.logb
  exact div_le_div_of_nonneg_right (ent_id_le_log_card_univ hp) (le_of_lt (Real.log_pos (by norm_num)))

/-- Empirical `N`-type class `T_t^N = {s : Fin N → Ω | ∀ ω, #{r | s r = ω} = t ω}`. -/
def typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) (t : Ω → ℕ) : Finset (Fin N → Ω) :=
  Finset.univ.filter (fun s => ∀ ω : Ω, (Finset.univ.filter (fun r : Fin N => s r = ω)).card = t ω)

private def typeClassOn {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (I : Finset ι) (s : Finset Ω) (t : Ω → ℕ) : Finset (I → Ω) :=
  Finset.univ.filter fun f =>
    (∀ i : I, f i ∈ s) ∧
    (∀ ω ∈ s, (Finset.univ.filter (fun i : I => f i = ω)).card = t ω)

private lemma card_typeClassOn_eq_multinomial {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (s : Finset Ω) (t : Ω → ℕ) :
    ∀ (I : Finset ι), I.card = ∑ ω ∈ s, t ω →
      (typeClassOn I s t).card = Nat.multinomial s t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro I hI
    have hIemp : I = ∅ := Finset.card_eq_zero.mp (by simpa using hI)
    subst hIemp
    have huniv : typeClassOn (∅ : Finset ι) (∅ : Finset Ω) t = Finset.univ := by
      ext f
      simp only [typeClassOn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => (Finset.notMem_empty i.1 i.2).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_empty, pow_zero,
        Nat.multinomial_empty]
  | @insert a s ha ih =>
    intro I hI
    rw [Finset.sum_insert ha] at hI
    let fibA : (I → Ω) → Finset ι := fun f => I.filter (fun i => ∃ hi : i ∈ I, f ⟨i, hi⟩ = a)
    have hmaps : ((typeClassOn I (insert a s) t : Set (I → Ω))).MapsTo fibA (I.powersetCard (t a)) := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      have hbij : (fibA f).card = (Finset.univ.filter (fun i : I => f i = a)).card := by
        refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
        · intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨_, hfa⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩
        · intro i₁ _ i₂ _ heq
          exact congrArg (Subtype.val : I → ι) heq
        · intro i hi
          exact ⟨i.1, Finset.mem_filter.mpr ⟨i.2, i.2, (Finset.mem_filter.mp hi).2⟩, Subtype.ext rfl⟩
      rw [hbij]
      exact hf'.2 a (Finset.mem_insert_self a s)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ A ∈ I.powersetCard (t a),
        ((typeClassOn I (insert a s) t).filter (fun f => fibA f = A)).card =
          (typeClassOn (I \ A) s t).card := by
      intro A hA
      have hA_sub : A ⊆ I := (Finset.mem_powersetCard.mp hA).1
      have hA_card : A.card = t a := (Finset.mem_powersetCard.mp hA).2
      refine Finset.card_bij
        (fun f _ => fun i : (I \ A : Finset ι) => f ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hf_mem, hfib_eq⟩
        have hf' := (Finset.mem_filter.mp hf_mem).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          have hiI : i.1 ∈ I := (Finset.mem_sdiff.mp i.2).1
          have hiNotA : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
          have hne : f ⟨i.1, hiI⟩ ≠ a := fun hfa => by
            have hx : i.1 ∈ fibA f := Finset.mem_filter.mpr ⟨hiI, hiI, hfa⟩
            have hxA : i.1 ∈ A := by
              have hmem := Finset.ext_iff.mp hfib_eq i.1
              exact hmem.mp hx
            exact hiNotA hxA
          rcases Finset.mem_insert.mp (hf'.1 ⟨i.1, hiI⟩) with hfa | hfs
          · exact (hne hfa).elim
          · exact hfs
        · intro ω hω
          have hω_ne : ω ≠ a := fun heq => ha (heq ▸ hω)
          have hbij :
              (Finset.univ.filter (fun i : (I \ A : Finset ι) =>
                  f ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩ = ω)).card =
                (Finset.univ.filter (fun i : I => f i = ω)).card := by
            refine Finset.card_bij (fun i _ => ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ heq
              exact Subtype.ext (congrArg (Subtype.val : I → ι) heq)
            · intro i hi
              have hfω : f i = ω := (Finset.mem_filter.mp hi).2
              have hiNotA : i.1 ∉ A := by
                intro hiA
                rw [← hfib_eq] at hiA
                rcases (Finset.mem_filter.mp hiA).2 with ⟨_, hfa⟩
                exact hω_ne (hfω.symm.trans hfa)
              exact ⟨⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiNotA⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfω⟩, Subtype.ext rfl⟩
          rw [hbij]
          exact hf'.2 ω (Finset.mem_insert_of_mem hω)
      · intro f₁ hf₁ f₂ hf₂ hres
        have hfib₁ : fibA f₁ = A := (Finset.mem_filter.mp hf₁).2
        have hfib₂ : fibA f₂ = A := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases hiA : i.1 ∈ A
        · have h1 : i.1 ∈ fibA f₁ := hfib₁.symm ▸ hiA
          have h2 : i.1 ∈ fibA f₂ := hfib₂.symm ▸ hiA
          rcases (Finset.mem_filter.mp h1).2 with ⟨_, hfa₁⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨_, hfa₂⟩
          exact hfa₁.trans hfa₂.symm
        · exact congrFun hres ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiA⟩⟩
      · intro g hg
        have hg' := (Finset.mem_filter.mp hg).2
        let f : I → Ω := fun i =>
          if hi : i.1 ∈ A then a else g ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
        have hfib_f : fibA f = A := by
          ext j
          simp only [fibA, Finset.mem_filter]
          constructor
          · rintro ⟨_, hjI, hfa⟩
            dsimp [f] at hfa
            split_ifs at hfa with hjA
            · exact hjA
            · exfalso
              have hgs := hg'.1 ⟨j, Finset.mem_sdiff.mpr ⟨hjI, hjA⟩⟩
              rw [hfa] at hgs
              exact ha hgs
          · intro hjA
            exact ⟨hA_sub hjA, hA_sub hjA, by simp [f, hjA]⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hfib_f⟩, ?_⟩
        · intro i
          dsimp [f]
          split_ifs with hiA
          · exact Finset.mem_insert_self a s
          · exact Finset.mem_insert_of_mem (hg'.1 _)
        · intro ω hω
          rcases Finset.mem_insert.mp hω with hωa | hωs
          · rw [hωa]
            have hbij : (Finset.univ.filter (fun i : I => f i = a)).card = A.card := by
              refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
              · intro i hi
                have hfa : f i = a := (Finset.mem_filter.mp hi).2
                have hi_fib : i.1 ∈ fibA f := Finset.mem_filter.mpr ⟨i.2, i.2, hfa⟩
                rwa [hfib_f] at hi_fib
              · intro i₁ _ i₂ _ heq
                exact Subtype.ext heq
              · intro j hjA
                exact ⟨⟨j, hA_sub hjA⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hjA]⟩, rfl⟩
            rw [hbij, hA_card]
          · have hω_ne : ω ≠ a := fun heq => ha (heq ▸ hωs)
            have hbij :
                (Finset.univ.filter (fun i : I => f i = ω)).card =
                  (Finset.univ.filter (fun i : (I \ A : Finset ι) => g i = ω)).card := by
              refine Finset.card_bij
                (fun i hi => ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, fun hiA => by
                  have hfa : f i = ω := (Finset.mem_filter.mp hi).2
                  simp [f, hiA] at hfa
                  exact hω_ne hfa.symm⟩⟩) ?_ ?_ ?_
              · intro i hi
                have hfa : f i = ω := (Finset.mem_filter.mp hi).2
                have hiNotA : i.1 ∉ A := fun hiA => by
                  simp [f, hiA] at hfa
                  exact hω_ne hfa.symm
                simp only [f, hiNotA, ↓reduceDIte] at hfa
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩
              · intro i₁ _ i₂ _ heq
                exact Subtype.ext (congrArg (Subtype.val : (I \ A : Finset ι) → ι) heq)
              · intro i hi
                have hiI : i.1 ∈ I := (Finset.mem_sdiff.mp i.2).1
                have hiNotA : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
                refine ⟨⟨i.1, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
                simp [f, hiNotA, (Finset.mem_filter.mp hi).2]
            rw [hbij]
            exact hg'.2 ω hωs
        · funext i
          have hiNotA : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
          simp [f, hiNotA]
    rw [Finset.sum_congr rfl hfiber]
    have hinner : ∀ A ∈ I.powersetCard (t a), (typeClassOn (I \ A) s t).card = Nat.multinomial s t := by
      intro A hA
      have hA_sub : A ⊆ I := (Finset.mem_powersetCard.mp hA).1
      have hA_card : A.card = t a := (Finset.mem_powersetCard.mp hA).2
      refine ih (I \ A) ?_
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, hA_card, hI]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        hI, Nat.multinomial_insert ha]

lemma card_typeClass_eq_multinomial {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {N : ℕ} {t : Ω → ℕ} (ht : (∑ ω : Ω, t ω) = N) :
    (typeClass N t).card = Nat.multinomial Finset.univ t := by
  have hbij : (typeClass N t).card =
      (typeClassOn (Finset.univ : Finset (Fin N)) (Finset.univ : Finset Ω) t).card := by
    refine Finset.card_bij (fun s _ => fun i : (Finset.univ : Finset (Fin N)) => s i.1) ?_ ?_ ?_
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => Finset.mem_univ _, fun ω _ => ?_⟩
      rw [← (Finset.mem_filter.mp hs).2 ω]
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq
        exact Subtype.ext heq
      · intro r hr
        exact ⟨⟨r, Finset.mem_univ r⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩
    · intro s₁ _ s₂ _ heq
      funext r
      exact congrFun heq ⟨r, Finset.mem_univ r⟩
    · intro f hf
      refine ⟨fun r => f ⟨r, Finset.mem_univ r⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ω => ?_⟩, ?_⟩
      · rw [← (Finset.mem_filter.mp hf).2.2 ω (Finset.mem_univ ω)]
        refine Finset.card_bij (fun r _ => ⟨r, Finset.mem_univ r⟩) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
        · intro r₁ _ r₂ _ heq
          exact congrArg Subtype.val heq
        · intro i hi
          exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
            Subtype.ext rfl⟩
      · funext i
        rfl
  rw [hbij]
  exact card_typeClassOn_eq_multinomial Finset.univ t Finset.univ (by simp [ht])

private lemma prod_prob_type_eq_exp_neg_ent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {N : ℕ} (hN : 1 ≤ N) {t : Ω → ℕ} :
    let p : Ω → ℝ := fun ω => (t ω : ℝ) / (N : ℝ)
    (∏ ω : Ω, p ω ^ t ω) = Real.exp (-(N : ℝ) * ent p id) := by
  intro p
  rw [ent_id_eq_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  rcases Nat.eq_zero_or_pos (t ω) with h0 | hpos
  · simp [p, h0]
  · have hp_pos : 0 < p ω := div_pos (Nat.cast_pos.mpr hpos) hN_pos
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos]
    congr 1
    simp only [Real.negMulLog, p]
    field_simp [hN_ne]

private lemma two_rpow_entBits_eq_exp_ent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (N : ℕ) :
    (2 : ℝ) ^ ((N : ℝ) * entBits p id) = Real.exp ((N : ℝ) * ent p id) := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos h2_pos]
  congr 1
  unfold entBits
  field_simp [hlog2_ne]

/-- Method of types upper bound: `|T_t^N| ≤ 2^{N * H_2(t/N)}`. -/
theorem card_typeClass_le_two_rpow_entBits {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {N : ℕ} (hN : 1 ≤ N) {t : Ω → ℕ} (ht : (∑ ω : Ω, t ω) = N) :
    let p : Ω → ℝ := fun ω => (t ω : ℝ) / (N : ℝ)
    ((typeClass N t).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entBits p id) := by
  intro p
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_nonneg : ∀ ω, 0 ≤ p ω := fun ω => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
  have hp_sum : (∑ ω : Ω, p ω) = 1 := by
    simp only [p, ← Finset.sum_div]
    have hcast : (∑ ω : Ω, (t ω : ℝ)) = (N : ℝ) := by exact_mod_cast ht
    rw [hcast, div_self (ne_of_gt hN_pos)]
  have hprod_s : ∀ s ∈ typeClass N t, (∏ r : Fin N, p (s r)) = ∏ ω : Ω, p ω ^ t ω := by
    intro s hs
    have hmaps : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).MapsTo s (Finset.univ : Finset Ω) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun r => p (s r))]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hcongr : (∏ r ∈ Finset.univ.filter (fun r : Fin N => s r = ω), p (s r)) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin N => s r = ω), p ω :=
      Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.prod_const, (Finset.mem_filter.mp hs).2 ω]
  have hsum_le : ((typeClass N t).card : ℝ) * (∏ ω : Ω, p ω ^ t ω) ≤ 1 := by
    calc ((typeClass N t).card : ℝ) * (∏ ω : Ω, p ω ^ t ω)
        = ∑ _s ∈ typeClass N t, (∏ ω : Ω, p ω ^ t ω) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s ∈ typeClass N t, ∏ r : Fin N, p (s r) :=
            Finset.sum_congr rfl fun s hs => (hprod_s s hs).symm
      _ ≤ ∑ s : Fin N → Ω, ∏ r : Fin N, p (s r) :=
            Finset.sum_le_univ_sum_of_nonneg fun s => Finset.prod_nonneg fun r _ => hp_nonneg (s r)
      _ = ∏ _r : Fin N, (∑ ω : Ω, p ω) := (Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => p ω)).symm
      _ = 1 := by simp [hp_sum]
  rw [prod_prob_type_eq_exp_neg_ent hN] at hsum_le
  rw [two_rpow_entBits_eq_exp_ent]
  have hexp_pos : 0 < Real.exp ((N : ℝ) * ent p id) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hexp_pos)
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero : -(N : ℝ) * ent p id + (N : ℝ) * ent p id = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

private lemma factorial_add_le_pow_mul_factorial (b d M : ℕ) (hM : b + d ≤ M) :
    (b + d)! ≤ M ^ d * b ! := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hrec : (b + d)! ≤ M ^ d * b ! := ih (by omega)
    have hstep : b + d + 1 ≤ M := by omega
    calc (b + (d + 1))!
        = (b + d + 1) * (b + d)! := by rw [← add_assoc, Nat.factorial_succ]
      _ ≤ M * (M ^ d * b !) := Nat.mul_le_mul hstep hrec
      _ = M ^ (d + 1) * b ! := by rw [pow_succ']; ring

private lemma pow_mul_factorial_le (a b : ℕ) : a ^ b * a ! ≤ a ^ a * b ! := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      calc a ^ (a + (d + 1)) * a !
          = a * (a ^ (a + d) * a !) := by rw [← add_assoc, pow_succ']; ring
        _ ≤ a * (a ^ a * (a + d)!) := Nat.mul_le_mul_left a ih
        _ ≤ (a + d + 1) * (a ^ a * (a + d)!) := Nat.mul_le_mul_right _ (by omega)
        _ = a ^ a * (a + (d + 1))! := by rw [← add_assoc, Nat.factorial_succ]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hfac := factorial_add_le_pow_mul_factorial b d (b + d) le_rfl
    calc (b + d) ^ b * (b + d)!
        ≤ (b + d) ^ b * ((b + d) ^ d * b !) := Nat.mul_le_mul_left _ hfac
      _ = (b + d) ^ (b + d) * b ! := by rw [pow_add, mul_assoc]

lemma card_piAntidiag_univ_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset Ω) N).card ≤ (N + 1) ^ Fintype.card Ω := by
  have hsub : Finset.piAntidiag (Finset.univ : Finset Ω) N ⊆
      Fintype.piFinset (fun _ : Ω => Finset.range (N + 1)) := by
    intro k hk
    rw [Finset.mem_piAntidiag] at hk
    rw [Fintype.mem_piFinset]
    intro ω
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)
    have hk1 : (∑ x : Ω, k x) = N := hk.1
    omega
  calc (Finset.piAntidiag (Finset.univ : Finset Ω) N).card
      ≤ (Fintype.piFinset (fun _ : Ω => Finset.range (N + 1))).card := Finset.card_le_card hsub
    _ = (N + 1) ^ Fintype.card Ω := by simp [Fintype.card_piFinset]

/-- Method of types lower bound: `2^{N * H_2(t/N)} ≤ (N + 1)^{|Ω|} * |T_t^N|`. -/
theorem two_rpow_entBits_le_poly_mul_card_typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {N : ℕ} (hN : 1 ≤ N) {t : Ω → ℕ} (ht : (∑ ω : Ω, t ω) = N) :
    let p : Ω → ℝ := fun ω => (t ω : ℝ) / (N : ℝ)
    (2 : ℝ) ^ ((N : ℝ) * entBits p id) ≤
      ((N + 1 : ℝ) ^ Fintype.card Ω) * ((typeClass N t).card : ℝ) := by
  intro p
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_pow_pos : 0 < (N : ℝ) ^ N := pow_pos hN_pos N
  have hp_sum : (∑ ω : Ω, p ω) = 1 := by
    simp only [p, ← Finset.sum_div]
    have hcast : (∑ ω : Ω, (t ω : ℝ)) = (N : ℝ) := by exact_mod_cast ht
    rw [hcast, div_self (ne_of_gt hN_pos)]
  have hmode : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset Ω) N,
      (Nat.multinomial Finset.univ k : ℝ) * (∏ ω : Ω, p ω ^ k ω) ≤
        (Nat.multinomial Finset.univ t : ℝ) * (∏ ω : Ω, p ω ^ t ω) := by
    intro k hk
    have hk_sum : (∑ ω : Ω, k ω) = N := (Finset.mem_piAntidiag.mp hk).1
    have hnat :
        Nat.multinomial Finset.univ k * (∏ ω : Ω, t ω ^ k ω) ≤
          Nat.multinomial Finset.univ t * (∏ ω : Ω, t ω ^ t ω) := by
      have hfac_pos : 0 < (∏ ω : Ω, (k ω)!) * (∏ ω : Ω, (t ω)!) :=
        Nat.mul_pos (Finset.prod_pos fun ω _ => Nat.factorial_pos _)
          (Finset.prod_pos fun ω _ => Nat.factorial_pos _)
      refine Nat.le_of_mul_le_mul_left ?_ hfac_pos
      have hlhs :
          ((∏ ω : Ω, (k ω)!) * (∏ ω : Ω, (t ω)!)) *
            (Nat.multinomial Finset.univ k * (∏ ω : Ω, t ω ^ k ω)) =
          N ! * (∏ ω : Ω, (t ω ^ k ω * (t ω)!)) := by
        calc ((∏ ω : Ω, (k ω)!) * (∏ ω : Ω, (t ω)!)) *
              (Nat.multinomial Finset.univ k * (∏ ω : Ω, t ω ^ k ω))
            = ((∏ ω : Ω, (k ω)!) * Nat.multinomial Finset.univ k) *
              ((∏ ω : Ω, t ω ^ k ω) * (∏ ω : Ω, (t ω)!)) := by ring
          _ = (∑ ω : Ω, k ω)! * (∏ ω : Ω, (t ω ^ k ω * (t ω)!)) := by
              rw [Nat.multinomial_spec, Finset.prod_mul_distrib]
          _ = N ! * (∏ ω : Ω, (t ω ^ k ω * (t ω)!)) := by rw [hk_sum]
      have hrhs :
          ((∏ ω : Ω, (k ω)!) * (∏ ω : Ω, (t ω)!)) *
            (Nat.multinomial Finset.univ t * (∏ ω : Ω, t ω ^ t ω)) =
          N ! * (∏ ω : Ω, (t ω ^ t ω * (k ω)!)) := by
        calc ((∏ ω : Ω, (k ω)!) * (∏ ω : Ω, (t ω)!)) *
              (Nat.multinomial Finset.univ t * (∏ ω : Ω, t ω ^ t ω))
            = ((∏ ω : Ω, (t ω)!) * Nat.multinomial Finset.univ t) *
              ((∏ ω : Ω, t ω ^ t ω) * (∏ ω : Ω, (k ω)!)) := by ring
          _ = (∑ ω : Ω, t ω)! * (∏ ω : Ω, (t ω ^ t ω * (k ω)!)) := by
              rw [Nat.multinomial_spec, Finset.prod_mul_distrib]
          _ = N ! * (∏ ω : Ω, (t ω ^ t ω * (k ω)!)) := by rw [ht]
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul_left _
        (Finset.prod_le_prod fun ω _ => pow_mul_factorial_le (t ω) (k ω))
    have hprod_div : ∀ f : Ω → ℕ, (∑ ω : Ω, f ω) = N →
        (∏ ω : Ω, p ω ^ f ω) = (∏ ω : Ω, (t ω : ℝ) ^ f ω) / (N : ℝ) ^ N := by
      intro f hf
      simp only [p, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hf]
    rw [hprod_div k hk_sum, hprod_div t ht, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pow_pos)
    exact_mod_cast hnat
  have h1 : (1 : ℝ) ≤
      ((Finset.piAntidiag (Finset.univ : Finset Ω) N).card : ℝ) *
        ((Nat.multinomial Finset.univ t : ℝ) * (∏ ω : Ω, p ω ^ t ω)) := by
    calc (1 : ℝ) = (∑ ω : Ω, p ω) ^ N := by rw [hp_sum, one_pow]
      _ = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset Ω) N,
            (Nat.multinomial Finset.univ k : ℝ) * (∏ ω : Ω, p ω ^ k ω) :=
          Finset.sum_pow_eq_sum_piAntidiag Finset.univ p N
      _ ≤ ∑ _k ∈ Finset.piAntidiag (Finset.univ : Finset Ω) N,
            (Nat.multinomial Finset.univ t : ℝ) * (∏ ω : Ω, p ω ^ t ω) :=
          Finset.sum_le_sum hmode
      _ = ((Finset.piAntidiag (Finset.univ : Finset Ω) N).card : ℝ) *
            ((Nat.multinomial Finset.univ t : ℝ) * (∏ ω : Ω, p ω ^ t ω)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_pi :
      ((Finset.piAntidiag (Finset.univ : Finset Ω) N).card : ℝ) ≤ (N + 1 : ℝ) ^ Fintype.card Ω := by
    exact_mod_cast card_piAntidiag_univ_le (Ω := Ω) N
  have hprod_nonneg : 0 ≤ (Nat.multinomial Finset.univ t : ℝ) * (∏ ω : Ω, p ω ^ t ω) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun ω _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)) _)
  have h2 : (1 : ℝ) ≤
      ((N + 1 : ℝ) ^ Fintype.card Ω) *
        ((typeClass N t).card : ℝ) * Real.exp (-(N : ℝ) * ent p id) := by
    rw [card_typeClass_eq_multinomial ht, ← prod_prob_type_eq_exp_neg_ent hN, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_pi hprod_nonneg)
  rw [two_rpow_entBits_eq_exp_ent]
  have hexp_pos : 0 < Real.exp ((N : ℝ) * ent p id) := Real.exp_pos _
  have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hexp_pos)
  rw [one_mul, mul_assoc, ← Real.exp_add] at h3
  have hzero : -(N : ℝ) * ent p id + (N : ℝ) * ent p id = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at h3
  exact h3

/-- Empirical `N`-type approximating a probability distribution `P` on a nonempty finite type `Ω`. -/
noncomputable def approxType {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x₀ : Ω) (P : Ω → ℝ) (N : ℕ) (x : Ω) : ℕ :=
  if x = x₀ then
    Nat.floor ((N : ℝ) * P x₀) + (N - ∑ y : Ω, Nat.floor ((N : ℝ) * P y))
  else
    Nat.floor ((N : ℝ) * P x)

/-- Empirical probability distribution `approxType / N`. -/
noncomputable def approxProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x₀ : Ω) (P : Ω → ℝ) (N : ℕ) (x : Ω) : ℝ :=
  (approxType x₀ P N x : ℝ) / (N : ℝ)

lemma sum_floor_mul_prob_le {Ω : Type*} [Fintype Ω]
    {P : Ω → ℝ} (hP : IsProb P) (N : ℕ) :
    (∑ y : Ω, Nat.floor ((N : ℝ) * P y)) ≤ N := by
  have hreal : ((∑ y : Ω, Nat.floor ((N : ℝ) * P y) : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    calc (∑ y : Ω, (Nat.floor ((N : ℝ) * P y) : ℝ))
        ≤ ∑ y : Ω, (N : ℝ) * P y :=
          Finset.sum_le_sum fun y _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hP.nonneg y))
      _ = (N : ℝ) * (∑ y : Ω, P y) := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) := by rw [hP.sum_eq_one, mul_one]
  exact_mod_cast hreal

lemma sum_approxType_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x₀ : Ω) {P : Ω → ℝ} (hP : IsProb P) (N : ℕ) :
    (∑ x : Ω, approxType x₀ P N x) = N := by
  have hle := sum_floor_mul_prob_le hP N
  have hrew : ∀ x : Ω,
      approxType x₀ P N x =
        Nat.floor ((N : ℝ) * P x) + if x = x₀ then (N - ∑ y : Ω, Nat.floor ((N : ℝ) * P y)) else 0 := by
    intro x
    unfold approxType
    split_ifs with hx
    · subst hx; simp
    · simp
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  exact Nat.add_sub_of_le hle

lemma isProb_approxProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x₀ : Ω) {P : Ω → ℝ} (hP : IsProb P) {N : ℕ} (hN : 1 ≤ N) :
    IsProb (approxProb x₀ P N) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun x => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_⟩
  simp only [approxProb, ← Finset.sum_div]
  have hcast : (∑ x : Ω, (approxType x₀ P N x : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_approxType_eq x₀ hP N
  rw [hcast, div_self (ne_of_gt hN_pos)]

lemma tendsto_approxProb {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (x₀ : Ω) {P : Ω → ℝ} (hP : IsProb P) :
    Filter.Tendsto (fun N : ℕ => approxProb x₀ P N) Filter.atTop (nhds P) := by
  rw [tendsto_pi_nhds]
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card Ω : ℝ) / ε + 1)
  refine ⟨max M 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_gt : (Fintype.card Ω : ℝ) / ε < (N : ℝ) := by
    have hMle : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have hrem_le : ((N - ∑ y : Ω, Nat.floor ((N : ℝ) * P y) : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have hle := sum_floor_mul_prob_le hP N
    rw [Nat.cast_sub hle]
    push_cast
    have hsum_gt : (N : ℝ) - (Fintype.card Ω : ℝ) ≤ ∑ y : Ω, (Nat.floor ((N : ℝ) * P y) : ℝ) := by
      have h1 : (∑ y : Ω, ((N : ℝ) * P y - 1)) ≤ ∑ y : Ω, (Nat.floor ((N : ℝ) * P y) : ℝ) :=
        Finset.sum_le_sum fun y _ => le_of_lt (Nat.sub_one_lt_floor ((N : ℝ) * P y))
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP.sum_eq_one, mul_one,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      exact h1
    linarith
  have hdiff_le : |(approxType x₀ P N x : ℝ) - (N : ℝ) * P x| ≤ (Fintype.card Ω : ℝ) := by
    have hfl_le : (Nat.floor ((N : ℝ) * P x) : ℝ) ≤ (N : ℝ) * P x :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hP.nonneg x))
    have hfl_gt : (N : ℝ) * P x - 1 < (Nat.floor ((N : ℝ) * P x) : ℝ) :=
      Nat.sub_one_lt_floor ((N : ℝ) * P x)
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      have : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨x₀⟩
      exact_mod_cast this
    unfold approxType
    split_ifs with hx
    · subst hx
      push_cast
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (N - ∑ y : Ω, Nat.floor ((N : ℝ) * P y))]
    · rw [abs_le]
      constructor <;> linarith
  rw [Real.dist_eq]
  have hrew : approxProb x₀ P N x - P x = ((approxType x₀ P N x : ℝ) - (N : ℝ) * P x) / (N : ℝ) := by
    unfold approxProb
    field_simp [ne_of_gt hN_pos]
  rw [hrew, abs_div, abs_of_pos hN_pos]
  calc |(approxType x₀ P N x : ℝ) - (N : ℝ) * P x| / (N : ℝ)
      ≤ (Fintype.card Ω : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hdiff_le (le_of_lt hN_pos)
    _ < ε := by
        rw [div_lt_iff₀ hN_pos]
        have h := (div_lt_iff₀ hε).mp hN_gt
        linarith

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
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

lemma continuous_entBits_id {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    Continuous (fun P : Ω → ℝ => entBits P id) := by
  have heq : (fun P : Ω → ℝ => entBits P id) =
      fun P => (∑ ω : Ω, Real.negMulLog (P ω)) / Real.log 2 := by
    ext P
    unfold entBits
    rw [ent_id_eq_sum]
  rw [heq]
  exact (continuous_sum_finset Finset.univ
    (fun (ω : Ω) (P : Ω → ℝ) => Real.negMulLog (P ω))
    fun ω _ => Real.continuous_negMulLog.comp (continuous_apply ω)).div_const _

lemma continuous_massOf {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (X : Ω → α) (a : α) :
    Continuous (fun P : Ω → ℝ => massOf P X a) := by
  unfold massOf
  exact continuous_sum_finset (Finset.univ.filter (fun ω : Ω => X ω = a))
    (fun (ω : Ω) (P : Ω → ℝ) => P ω) fun ω _ => continuous_apply ω

/-- Single-relation compactness coupling perturbation: if every coupling `Q ∈ Q_{Φ, P, R}`
    satisfies `entBits Q id ≤ U`, then for every `δ > 0` and all sufficiently large `N`, every
    coupling `Q' ∈ Q_{Φ, approxProb x₀ P N, R}` satisfies `entBits Q' id ≤ U + δ`. -/
lemma eventually_coupling_entBits_le_of_approxProb
    {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (x₀ : Φ) {P : Φ → ℝ} (hP : IsProb P)
    (R : Finset ((∀ j, V j) × (∀ j, V j))) (U δ : ℝ) (hδ : 0 < δ)
    (hU : ∀ Q : R → ℝ, InAVZCoupling Φ P R Q → entBits Q id ≤ U) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ Q' : R → ℝ,
      InAVZCoupling Φ (approxProb x₀ P N) R Q' → entBits Q' id ≤ U + δ := by
  let K : Set (R → ℝ) := {Q | IsProb Q ∧ U + δ ≤ entBits Q id}
  by_cases hKne : K.Nonempty
  · have hsub : K ⊆ Set.pi Set.univ (fun _ : R => Set.Icc (0 : ℝ) 1) := by
      intro Q hQ xy _
      refine ⟨hQ.1.nonneg xy, ?_⟩
      have hm := massOf_le_one hQ.1 id xy
      rwa [massOf_id] at hm
    have hclosed_nonneg : IsClosed {Q : R → ℝ | ∀ xy : R, 0 ≤ Q xy} := by
      have heq : {Q : R → ℝ | ∀ xy : R, 0 ≤ Q xy} =
          ⋂ xy : R, (fun Q : R → ℝ => Q xy) ⁻¹' Set.Ici 0 := by ext Q; simp
      rw [heq]
      exact isClosed_iInter fun xy => isClosed_Ici.preimage (continuous_apply xy)
    have hclosed_sum : IsClosed {Q : R → ℝ | (∑ xy : R, Q xy) = 1} :=
      isClosed_eq
        (continuous_sum_finset Finset.univ (fun (xy : R) (Q : R → ℝ) => Q xy)
          fun xy _ => continuous_apply xy)
        continuous_const
    have hclosed_ent : IsClosed {Q : R → ℝ | U + δ ≤ entBits Q id} :=
      isClosed_le continuous_const continuous_entBits_id
    have hclosed_K : IsClosed K := by
      have hK_eq : K =
          ({Q : R → ℝ | ∀ xy : R, 0 ≤ Q xy} ∩ {Q : R → ℝ | (∑ xy : R, Q xy) = 1}) ∩
          {Q : R → ℝ | U + δ ≤ entBits Q id} := by
        ext Q
        simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hQ, hent⟩
          exact ⟨⟨hQ.nonneg, hQ.sum_eq_one⟩, hent⟩
        · rintro ⟨⟨hnn, hsum⟩, hent⟩
          exact ⟨⟨hnn, hsum⟩, hent⟩
      rw [hK_eq]
      exact (hclosed_nonneg.inter hclosed_sum).inter hclosed_ent
    have hcomp_K : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed_K hsub
    let g : (R → ℝ) → ℝ := fun Q =>
      ∑ j : Fin k, ∑ v : V j,
        (|massOf Q (fun xy => xy.1.1 j) v - massOf P (fun x => x.1 j) v| +
         |massOf Q (fun xy => xy.1.2 j) v - massOf P (fun x => x.1 j) v|)
    have hg_cont : Continuous g := by
      refine continuous_sum_finset Finset.univ _ fun j _ =>
        continuous_sum_finset Finset.univ _ fun v _ => ?_
      exact ((continuous_massOf _ v).sub continuous_const).abs.add
        ((continuous_massOf _ v).sub continuous_const).abs
    obtain ⟨Q₀, hQ₀K, hQ₀min⟩ := hcomp_K.exists_isMinOn hKne hg_cont.continuousOn
    have hg_nonneg : ∀ Q : R → ℝ, 0 ≤ g Q := fun Q =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun v _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hgQ₀_pos : 0 < g Q₀ := by
      rcases eq_or_lt_of_le (hg_nonneg Q₀) with h0 | hpos
      · exfalso
        have hzero : g Q₀ = 0 := h0.symm
        have hmarg : ∀ j : Fin k, ∀ v : V j,
            massOf Q₀ (fun xy => xy.1.1 j) v = massOf P (fun x => x.1 j) v ∧
            massOf Q₀ (fun xy => xy.1.2 j) v = massOf P (fun x => x.1 j) v := by
          intro j v
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
            Finset.sum_nonneg fun v' _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
            hzero j (Finset.mem_univ j)
          have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ =>
            add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hj0 v (Finset.mem_univ v)
          have h1 : |massOf Q₀ (fun xy => xy.1.1 j) v - massOf P (fun x => x.1 j) v| = 0 :=
            le_antisymm (by linarith [abs_nonneg (massOf Q₀ (fun xy => xy.1.2 j) v - massOf P (fun x => x.1 j) v)]) (abs_nonneg _)
          have h2 : |massOf Q₀ (fun xy => xy.1.2 j) v - massOf P (fun x => x.1 j) v| = 0 :=
            le_antisymm (by linarith [abs_nonneg (massOf Q₀ (fun xy => xy.1.1 j) v - massOf P (fun x => x.1 j) v)]) (abs_nonneg _)
          exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), sub_eq_zero.mp (abs_eq_zero.mp h2)⟩
        have hQ₀_le : entBits Q₀ id ≤ U := hU Q₀ ⟨hQ₀K.1, hmarg⟩
        linarith [hQ₀K.2]
      · exact hpos
    let disc : ℕ → ℝ := fun N =>
      ∑ j : Fin k, ∑ v : V j,
        (|massOf (approxProb x₀ P N) (fun x => x.1 j) v - massOf P (fun x => x.1 j) v| +
         |massOf (approxProb x₀ P N) (fun x => x.1 j) v - massOf P (fun x => x.1 j) v|)
    have hdisc_tend : Filter.Tendsto disc Filter.atTop (nhds 0) := by
      have hcont_disc : Continuous (fun P' : Φ → ℝ =>
          ∑ j : Fin k, ∑ v : V j,
            (|massOf P' (fun x => x.1 j) v - massOf P (fun x => x.1 j) v| +
             |massOf P' (fun x => x.1 j) v - massOf P (fun x => x.1 j) v|)) :=
        continuous_sum_finset Finset.univ _ fun j _ =>
          continuous_sum_finset Finset.univ _ fun v _ =>
            ((continuous_massOf _ v).sub continuous_const).abs.add
              ((continuous_massOf _ v).sub continuous_const).abs
      have h0 : (∑ j : Fin k, ∑ v : V j,
          (|massOf P (fun x => x.1 j) v - massOf P (fun x => x.1 j) v| +
           |massOf P (fun x => x.1 j) v - massOf P (fun x => x.1 j) v|)) = 0 := by
        simp
      have ht := (hcont_disc.tendsto P).comp (tendsto_approxProb x₀ hP)
      rwa [h0] at ht
    have hev : ∀ᶠ N in Filter.atTop, disc N < g Q₀ :=
      hdisc_tend.eventually (gt_mem_nhds hgQ₀_pos)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₁, hN₁⟩
    refine ⟨N₁, fun N hN Q' hQ' => ?_⟩
    have hgQ'_eq : g Q' = disc N := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
      rw [(hQ'.2 j v).1, (hQ'.2 j v).2]
    have hgQ'_lt : g Q' < g Q₀ := hgQ'_eq ▸ hN₁ N hN
    by_contra hgt
    have hQ'_mem : Q' ∈ K := ⟨hQ'.1, le_of_lt (not_le.mp hgt)⟩
    exact not_lt_of_ge (hQ₀min hQ'_mem) hgQ'_lt
  · refine ⟨0, fun N _ Q' hQ' => ?_⟩
    by_contra hgt
    exact hKne ⟨Q', hQ'.1, le_of_lt (not_le.mp hgt)⟩

end MethodOfTypes

end FourAP
