import FourAP.SubrankFive.TypesAndBehrend
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Bertrand

set_option autoImplicit false

/-!
# Unconditional Proof of AVZ Theorem 3 (`AVZTheorem3General`) for All `k ≥ 2`

Proves `FourAP.avzTheorem3General : FourAP.AVZTheorem3General` unconditionally (zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `k = 2` matching base case (tightness + injectivity imply `Φ^{⊠ 1}` is already an induced matching).
2. Rational-to-`ZMod M` rank transfer `avzDiffRank α R ≤ zmodDiffRank α M R` for all primes `M > M₀`
   via `Module.Basis.ofSpan`, `LinearMap.exists_leftInverse_of_injective`, and denominator clearing.
3. Random modular hash over `ZMod M` (`k = m + 1`, `m ≥ 2`) with fixed-dimension `L` Behrend
   `m`-average-free target `S`, exact Claim 1 (`|Ψ_N| * |S| * M^N`), and Claim 2 kernel counting
   (`LinearMap.finrank_range_add_finrank_ker` + `Module.card_eq_pow_finrank`).
4. Connected-component pruning (`exists_isInducedMatching_of_coord_filter`), Bertrand prime choice
   `M ∈ (K, 2K]`, and asymptotic limits `N → ∞`, `L → ∞`, `δ → 0⁺`.
-/

namespace FourAP

open scoped BigOperators Topology

/-! ## Section 1: Statement of `AVZTheorem3General` & `k = 2` Base Case -/

/-- General statement of Arunachalam–Vrana–Zuiddam, *Electron. J. Combin.* 27(3) (2020), P3.12,
    `doi:10.37236/9019`, Theorem 3 (= Theorem 1.3 of `arXiv:1905.03148v1`), in universe `0` with
    the `B ≤ entBits P id` premise covering matching hypergraphs where `mathscr{R}(Φ)` is empty (`B1`, `R3`, `R5`). -/
def AVZTheorem3General : Prop :=
  ∀ {k : ℕ} (_hk : 2 ≤ k) {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (_hΦ : Φ.Nonempty)
    (α : ∀ j : Fin k, V j → ℤ) (_hα_inj : ∀ j, Function.Injective (α j))
    (_hα_sum : ∀ a ∈ Φ, ∑ j : Fin k, α j (a j) = 0)
    (P : Φ → ℝ) (_hP : IsProb P) (B : ℝ),
    B ≤ entBits P id →
    (∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ Q : R → ℝ, InAVZCoupling Φ P R Q →
        B ≤ entBits P id - ((k : ℝ) - 2) * ((entBits Q id - entBits P id) / (avzDiffRank α R : ℝ))) →
    B ≤ Real.logb 2 (asympHypergraphSubrank Φ)

private lemma avzTheorem3_two {V : Fin 2 → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (hΦ : Φ.Nonempty)
    (α : ∀ j : Fin 2, V j → ℤ) (hα_inj : ∀ j, Function.Injective (α j))
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin 2, α j (a j) = 0)
    (P : Φ → ℝ) (hP : IsProb P) (B : ℝ) (hB : B ≤ entBits P id) :
    B ≤ Real.logb 2 (asympHypergraphSubrank Φ) := by
  have hdisj : ∀ a ∈ Φ, ∀ b ∈ Φ, ∀ j : Fin 2, a j = b j → a = b := by
    intro a ha b hb j hj
    have ha01 := hα_sum a ha
    have hb01 := hα_sum b hb
    rw [Fin.sum_univ_two] at ha01 hb01
    fin_cases j
    · dsimp at hj
      have h1 : α 1 (a 1) = α 1 (b 1) := by linarith [congrArg (α 0) hj]
      have ha1b1 : a 1 = b 1 := hα_inj 1 h1
      funext i
      fin_cases i
      · exact hj
      · exact ha1b1
    · dsimp at hj
      have h0 : α 0 (a 0) = α 0 (b 0) := by linarith [congrArg (α 1) hj]
      have ha0b0 : a 0 = b 0 := hα_inj 0 h0
      funext i
      fin_cases i
      · exact ha0b0
      · exact hj
  have hmatch1 : IsInducedMatching (hypergraphKronPow Φ 1) (hypergraphKronPow Φ 1) := by
    refine ⟨Finset.Subset.refl _, fun a ha _ => ha, ?_⟩
    intro X hX Y hY hne j hj
    apply hne
    have hX0 : (fun i => X i 0) ∈ Φ := (Finset.mem_filter.mp hX).2 0
    have hY0 : (fun i => Y i 0) ∈ Φ := (Finset.mem_filter.mp hY).2 0
    have heq0 : (fun i => X i 0) = (fun i => Y i 0) :=
      hdisj _ hX0 _ hY0 j (congrFun hj 0)
    funext i r
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    exact congrFun heq0 i
  have hcard1 : (hypergraphKronPow Φ 1).card = Φ.card := by
    refine Finset.card_bij (fun X _ => fun j => X j 0) ?_ ?_ ?_
    · intro X hX
      exact (Finset.mem_filter.mp hX).2 0
    · intro X₁ _ X₂ _ heq
      funext j r
      have hr0 : r = 0 := Subsingleton.elim r 0
      subst hr0
      exact congrFun heq j
    · intro a ha
      exact ⟨fun j _ => a j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ha⟩, rfl⟩
  have hcard_le : (Φ.card : ℝ) ≤ asympHypergraphSubrank Φ := by
    have h1 : Φ.card ≤ hypergraphSubrank (hypergraphKronPow Φ 1) := by
      rw [← hcard1]
      exact card_le_hypergraphSubrank_of_isInducedMatching hmatch1
    have h1r : (Φ.card : ℝ) ≤ (hypergraphSubrank (hypergraphKronPow Φ 1) : ℝ) ^ (1 : ℝ)⁻¹ := by
      rw [inv_one, Real.rpow_one]
      exact_mod_cast h1
    exact h1r.trans (le_csSup (asympHypergraphSubrank_bddAbove Φ) ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩)
  have hcard_pos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΦ)
  have hent_le : entBits P id ≤ Real.logb 2 (Φ.card : ℝ) := by
    simpa [Fintype.card_coe] using entBits_id_le_logb_card_univ hP
  have hlog_le : Real.logb 2 (Φ.card : ℝ) ≤ Real.logb 2 (asympHypergraphSubrank Φ) := by
    unfold Real.logb
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hcard_pos hcard_le) (le_of_lt (Real.log_pos (by norm_num)))
  exact (hB.trans hent_le).trans hlog_le

/-! ## Section 2: Rational-to-`ZMod M` Rank Transfer -/

section RankTransfer

private def diffVecZ {k : ℕ} {V : Fin k → Type} (α : ∀ j : Fin k, V j → ℤ)
    (xy : (∀ j, V j) × (∀ j, V j)) : Fin k → ℤ :=
  fun j => α j (xy.1 j) - α j (xy.2 j)

private noncomputable def zmodDiffSpan {k : ℕ} {V : Fin k → Type}
    (α : ∀ j : Fin k, V j → ℤ) (M : ℕ) [Fact (Nat.Prime M)]
    (R : Finset ((∀ j, V j) × (∀ j, V j))) : Submodule (ZMod M) (Fin k → ZMod M) :=
  Submodule.span (ZMod M)
    {v : Fin k → ZMod M | ∃ xy ∈ R, ∀ j, v j = (diffVecZ α xy j : ZMod M)}

private lemma avzDiffRank_pos_of_inAVZRel {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} {α : ∀ j : Fin k, V j → ℤ} (hα_inj : ∀ j, Function.Injective (α j))
    {R : Finset ((∀ j, V j) × (∀ j, V j))} (hR : InAVZRel Φ R) :
    1 ≤ avzDiffRank α R := by
  rcases hR with ⟨_, ⟨xy₀, hxy₀, hne⟩, _⟩
  let v₀ : Fin k → ℚ := fun j => (diffVecZ α xy₀ j : ℚ)
  have hv₀_mem : v₀ ∈ Submodule.span ℚ
      {v : Fin k → ℚ | ∃ xy ∈ R, ∀ j, v j = ((α j (xy.1 j) - α j (xy.2 j) : ℤ) : ℚ)} :=
    Submodule.subset_span ⟨xy₀, hxy₀, fun _ => rfl⟩
  have hv₀_ne : v₀ ≠ 0 := by
    intro hz
    apply hne
    funext j
    have hj := congrFun hz j
    have hzj : α j (xy₀.1 j) - α j (xy₀.2 j) = 0 := by
      dsimp [v₀, diffVecZ] at hj
      exact_mod_cast hj
    exact hα_inj j (sub_eq_zero.mp hzj)
  have hpos : 0 < avzDiffRank α R := by
    unfold avzDiffRank
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v₀, hv₀_mem⟩, Subtype.coe_ne_coe.mp hv₀_ne⟩
  omega

private lemma avzDiffRank_le_dim {k : ℕ} {V : Fin k → Type}
    (α : ∀ j : Fin k, V j → ℤ) (R : Finset ((∀ j, V j) × (∀ j, V j))) :
    avzDiffRank α R ≤ k := by
  unfold avzDiffRank
  calc Module.finrank ℚ (Submodule.span ℚ
        {v : Fin k → ℚ | ∃ xy ∈ R, ∀ j, v j = ((α j (xy.1 j) - α j (xy.2 j) : ℤ) : ℚ)})
      ≤ Module.finrank ℚ (Fin k → ℚ) := Submodule.finrank_le _
    _ = k := by simp

private lemma exists_prime_threshold_single_rel {k : ℕ} {V : Fin k → Type}
    (α : ∀ j : Fin k, V j → ℤ) (R : Finset ((∀ j, V j) × (∀ j, V j))) :
    ∃ M₀ : ℕ, ∀ M : ℕ, [Fact (Nat.Prime M)] → M₀ < M →
      avzDiffRank α R ≤ Module.finrank (ZMod M) (zmodDiffSpan α M R) := by
  classical
  let S_gen : Set (Fin k → ℚ) :=
    {v : Fin k → ℚ | ∃ xy ∈ R, ∀ j, v j = ((α j (xy.1 j) - α j (xy.2 j) : ℤ) : ℚ)}
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ S_gen
  let S_W : Set W := {w : W | w.1 ∈ S_gen}
  have hspan_W : (⊤ : Submodule ℚ W) ≤ Submodule.span ℚ S_W := by
    intro w _
    have hw : w.1 ∈ Submodule.span ℚ S_gen := w.2
    have hmap : Submodule.map W.subtype (Submodule.span ℚ S_W) = Submodule.span ℚ S_gen := by
      rw [Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Submodule.coe_subtype, S_W, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ hu, fun hv => ⟨⟨v, Submodule.subset_span hv⟩, hv, rfl⟩⟩
    have hw_map : w.1 ∈ Submodule.map W.subtype (Submodule.span ℚ S_W) := hmap.symm ▸ hw
    rcases hw_map with ⟨u, hu, huw⟩
    have heq : u = w := Subtype.ext huw
    exact heq ▸ hu
  let b := Module.Basis.ofSpan hspan_W
  let instF : Fintype ((linearIndepOn_empty ℚ id).extend (Set.empty_subset S_W)) :=
    IsNoetherian.fintypeBasisIndex b
  let r : ℕ := avzDiffRank α R
  have hr_eq : @Fintype.card _ instF = r :=
    (Module.finrank_eq_card_basis b).symm
  let e : Fin r ≃ ((linearIndepOn_empty ℚ id).extend (Set.empty_subset S_W)) :=
    (Fin.castOrderIso hr_eq.symm).toEquiv.trans (@Fintype.equivFin _ instF).symm
  let bFin : Module.Basis (Fin r) ℚ W := b.reindex e.symm
  have hbFin_mem : ∀ i : Fin r, (bFin i).1 ∈ S_gen := by
    intro i
    have hrange : bFin i ∈ Set.range b := ⟨e i, by simp [bFin]⟩
    exact Module.Basis.ofSpan_subset hspan_W hrange
  choose g hg_mem hg_eq using hbFin_mem
  let vQ : Fin r → (Fin k → ℚ) := fun i j => (diffVecZ α (g i) j : ℚ)
  have hvQ_eq : ∀ i : Fin r, vQ i = (bFin i).1 := by
    intro i
    funext j
    exact (hg_eq i j).symm
  let F : (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun c j => ∑ i : Fin r, c i * vQ i j
      map_add' := fun c₁ c₂ => by
        funext j
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hF_apply : ∀ c : Fin r → ℚ, F c = ∑ i : Fin r, c i • (bFin i).1 := by
    intro c
    funext j
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hvQ_eq]
  have hF_ker : LinearMap.ker F = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, hF_apply] at hc
    have hsumW : (∑ i : Fin r, c i • bFin i) = 0 := by
      apply Subtype.ext
      simpa using hc
    have hli := Fintype.linearIndependent_iff.mp bFin.linearIndependent c hsumW
    funext i
    exact hli i
  obtain ⟨G, hGF⟩ := LinearMap.exists_leftInverse_of_injective F hF_ker
  let Gmat : Fin r → Fin k → ℚ := fun i j => G (Pi.single j 1) i
  have hGF_id : ∀ i₁ i₂ : Fin r,
      (∑ j : Fin k, Gmat i₁ j * (diffVecZ α (g i₂) j : ℚ)) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have h1 : G (F (Pi.single i₂ 1)) i₁ = (Pi.single i₂ (1 : ℚ) : Fin r → ℚ) i₁ := by
      have hcomp := LinearMap.congr_fun hGF (Pi.single i₂ 1)
      exact congrFun hcomp i₁
    have hF_single : F (Pi.single i₂ 1) = ∑ j : Fin k, (diffVecZ α (g i₂) j : ℚ) • Pi.single j (1 : ℚ) := by
      funext j
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vQ, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [hF_single, map_sum, Finset.sum_apply] at h1
    have hlhs :
        (∑ j : Fin k, G ((diffVecZ α (g i₂) j : ℚ) • Pi.single j (1 : ℚ)) i₁) =
          ∑ j : Fin k, Gmat i₁ j * (diffVecZ α (g i₂) j : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hlhs] at h1
    rw [h1, Pi.single_apply]
  let D : ℕ := ∏ i : Fin r, ∏ j : Fin k, (Gmat i j).den
  have hD_pos : 0 < D :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos (Gmat i j)
  let Amat : Fin r → Fin k → ℤ := fun i j =>
    (Gmat i j).num * ((D / (Gmat i j).den : ℕ) : ℤ)
  have hAmat_cast : ∀ i j, (Amat i j : ℚ) = (D : ℚ) * Gmat i j := by
    intro i j
    have hdvd_inner : (Gmat i j).den ∣ ∏ j' : Fin k, (Gmat i j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hdvd : (Gmat i j).den ∣ D :=
      hdvd_inner.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hden_ne : ((Gmat i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (Gmat i j))
    dsimp only [Amat]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
    calc ((Gmat i j).num : ℚ) * ((D : ℚ) / ((Gmat i j).den : ℚ))
        = (D : ℚ) * (((Gmat i j).num : ℚ) / ((Gmat i j).den : ℚ)) := by ring
      _ = (D : ℚ) * Gmat i j := by rw [Rat.num_div_den]
  have hZ_id : ∀ i₁ i₂ : Fin r,
      (∑ j : Fin k, Amat i₁ j * diffVecZ α (g i₂) j) = if i₁ = i₂ then (D : ℤ) else 0 := by
    intro i₁ i₂
    apply Int.cast_injective (α := ℚ)
    push_cast
    have h1 : (∑ j : Fin k, (Amat i₁ j : ℚ) * (diffVecZ α (g i₂) j : ℚ)) =
        (D : ℚ) * (∑ j : Fin k, Gmat i₁ j * (diffVecZ α (g i₂) j : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hAmat_cast, mul_assoc]
    rw [h1, hGF_id i₁ i₂]
    split_ifs <;> simp
  refine ⟨D, fun M hM_fact hDM => ?_⟩
  have hD_ne_zero : (D : ZMod M) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact not_le_of_gt hDM (Nat.le_of_dvd hD_pos hdvd)
  let vM : Fin r → zmodDiffSpan α M R := fun i =>
    ⟨fun j => (diffVecZ α (g i) j : ZMod M),
      Submodule.subset_span ⟨g i, hg_mem i, fun _ => rfl⟩⟩
  have hli_M : LinearIndependent (ZMod M) vM := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₁
    have hsum_j : ∀ j : Fin k, (∑ i : Fin r, c i * (diffVecZ α (g i) j : ZMod M)) = 0 := by
      intro j
      have h0 := congrFun (congrArg Subtype.val hc) j
      simpa [vM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hmul0 :
        (∑ j : Fin k, (Amat i₁ j : ZMod M) *
          (∑ i : Fin r, c i * (diffVecZ α (g i) j : ZMod M))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hsum_j j, mul_zero]
    have hswap :
        (∑ j : Fin k, (Amat i₁ j : ZMod M) *
          (∑ i : Fin r, c i * (diffVecZ α (g i) j : ZMod M))) =
        ∑ i : Fin r, c i *
          (∑ j : Fin k, (Amat i₁ j : ZMod M) * (diffVecZ α (g i) j : ZMod M)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hZM_id : ∀ i : Fin r,
        (∑ j : Fin k, (Amat i₁ j : ZMod M) * (diffVecZ α (g i) j : ZMod M)) =
          if i₁ = i then (D : ZMod M) else 0 := by
      intro i
      have hcZ := congrArg (Int.cast (R := ZMod M)) (hZ_id i₁ i)
      push_cast at hcZ
      split_ifs at hcZ ⊢ <;> simpa using hcZ
    rw [hswap] at hmul0
    simp_rw [hZM_id, mul_ite, mul_zero] at hmul0
    have heq_term : (∑ i : Fin r, if i₁ = i then c i * (D : ZMod M) else 0) = c i₁ * (D : ZMod M) := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hne
        simp [hne.symm]
      · intro h
        exact (h (Finset.mem_univ i₁)).elim
    rw [heq_term] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_right hD_ne_zero
  let injMap : (Fin r → ZMod M) →ₗ[ZMod M] zmodDiffSpan α M R :=
    { toFun := fun c => ∑ i : Fin r, c i • vM i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective injMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    funext i
    exact Fintype.linearIndependent_iff.mp hli_M c hc i
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [r] using hle

private lemma exists_uniform_prime_threshold {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (α : ∀ j : Fin k, V j → ℤ) :
    ∃ M₀ : ℕ, ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ M : ℕ, [Fact (Nat.Prime M)] → M₀ < M →
        avzDiffRank α R ≤ Module.finrank (ZMod M) (zmodDiffSpan α M R) := by
  classical
  let rels : Finset (Finset ((∀ j, V j) × (∀ j, V j))) := (Φ ×ˢ Φ).powerset
  have hex : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)),
      ∃ M₀ : ℕ, ∀ M : ℕ, [Fact (Nat.Prime M)] → M₀ < M →
        avzDiffRank α R ≤ Module.finrank (ZMod M) (zmodDiffSpan α M R) :=
    fun R => exists_prime_threshold_single_rel α R
  choose M₀_of hM₀_of using hex
  refine ⟨rels.sup M₀_of, fun R hR M hM hlt => ?_⟩
  have hR_mem : R ∈ rels := by
    rw [Finset.mem_powerset]
    intro xy hxy
    exact Finset.mem_product.mpr (Set.mem_prod.mp (hR.1 hxy))
  exact hM₀_of R M (lt_of_le_of_lt (Finset.le_sup hR_mem) hlt)

end RankTransfer

/-! ## Section 3: Random Modular Hash, Claim 1, Claim 2 Kernel Counting, and Averaging -/

section ModularHash

variable {m : ℕ} {V : Fin (m + 1) → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

private def hashInit (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) (i : Fin m)
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M)) (x : Fin N → V i.castSucc) : ZMod M :=
  ω.2 i + ∑ r : Fin N, ω.1 r * (α i.castSucc (x r) : ZMod M)

private def hashLast (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M)) (x : Fin N → V (Fin.last m)) : ZMod M :=
  (m : ZMod M)⁻¹ * ((∑ i : Fin m, ω.2 i) - ∑ r : Fin N, ω.1 r * (α (Fin.last m) (x r) : ZMod M))

private def hashAll (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M)) : ∀ j : Fin (m + 1), (Fin N → V j) → ZMod M :=
  Fin.lastCases (hashLast α N M ω) (fun i => hashInit α N M i ω)

omit [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] in
private lemma hashAll_castSucc (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M)) (i : Fin m) (x : Fin N → V i.castSucc) :
    hashAll α N M ω i.castSucc x = hashInit α N M i ω x := by
  simp [hashAll]

omit [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] in
private lemma hashAll_last (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M)) (x : Fin N → V (Fin.last m)) :
    hashAll α N M ω (Fin.last m) x = hashLast α N M ω x := by
  simp [hashAll]

private lemma sum_hashInit_eq_mul_hashLast
    {Φ : Finset (∀ j : Fin (m + 1), V j)}
    (α : ∀ j : Fin (m + 1), V j → ℤ)
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (N M : ℕ) [Fact (Nat.Prime M)] (hm_ne : (m : ZMod M) ≠ 0)
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M))
    {I : ∀ j : Fin (m + 1), Fin N → V j} (hI : I ∈ hypergraphKronPow Φ N) :
    (∑ i : Fin m, hashInit α N M i ω (I i.castSucc)) =
      (m : ZMod M) * hashLast α N M ω (I (Fin.last m)) := by
  have hI_phi := (Finset.mem_filter.mp hI).2
  unfold hashInit hashLast
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, ← mul_neg]
  congr 1
  have hsum_r := congrArg (Int.cast (R := ZMod M)) (hα_sum (fun j => I j r) (hI_phi r))
  rw [Fin.sum_univ_castSucc] at hsum_r
  push_cast at hsum_r
  exact eq_neg_of_add_eq_zero_left hsum_r

private lemma hashAll_eq_const_of_mem_avgFree
    {Φ : Finset (∀ j : Fin (m + 1), V j)}
    (α : ∀ j : Fin (m + 1), V j → ℤ)
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (N M : ℕ) [Fact (Nat.Prime M)] (hm : 1 ≤ m) (hm_ne : (m : ZMod M) ≠ 0)
    {S : Finset ℕ}
    (hS_bound : ∀ b ∈ S, m * b < M)
    (hS_free : ∀ (f : Fin m → ℕ) (y : ℕ), (∀ i : Fin m, f i ∈ S) → y ∈ S →
      (∑ i : Fin m, f i) = m * y → ∀ i : Fin m, f i = y)
    (ω : (Fin N → ZMod M) × (Fin m → ZMod M))
    {I : ∀ j : Fin (m + 1), Fin N → V j} (hI : I ∈ hypergraphKronPow Φ N)
    (hmem : ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S.image (Nat.cast : ℕ → ZMod M)) :
    ∃ y ∈ S, ∀ j : Fin (m + 1), hashAll α N M ω j (I j) = (y : ZMod M) := by
  have hex_i : ∀ i : Fin m, ∃ f : ℕ, f ∈ S ∧ (f : ZMod M) = hashInit α N M i ω (I i.castSucc) := by
    intro i
    have hi := hmem i.castSucc
    rw [hashAll_castSucc] at hi
    exact Finset.mem_image.mp hi
  choose f hf_mem hf_eq using hex_i
  have hlast := hmem (Fin.last m)
  rw [hashAll_last] at hlast
  rcases Finset.mem_image.mp hlast with ⟨y, hy_mem, hy_eq⟩
  have hmod_eq : ((∑ i : Fin m, f i : ℕ) : ZMod M) = ((m * y : ℕ) : ZMod M) := by
    push_cast
    simp_rw [hf_eq, hy_eq]
    exact sum_hashInit_eq_mul_hashLast α hα_sum N M hm_ne ω hI
  have hsum_lt : (∑ i : Fin m, f i) < M := by
    have hmul_sum : m * (∑ i : Fin m, f i) < m * M := by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      rw [Finset.mul_sum]
      calc (∑ i : Fin m, m * f i)
          < ∑ _i : Fin m, M := Finset.sum_lt_sum_of_nonempty hne fun i _ => hS_bound (f i) (hf_mem i)
        _ = m * M := by simp [Finset.sum_const, smul_eq_mul]
    exact lt_of_mul_lt_mul_left hmul_sum (Nat.zero_le m)
  have hmy_lt : m * y < M := hS_bound y hy_mem
  have hnat_eq : (∑ i : Fin m, f i) = m * y := by
    have hval := congrArg ZMod.val hmod_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hmy_lt] at hval
    exact hval
  have hf_all := hS_free f y hf_mem hy_mem hnat_eq
  refine ⟨y, hy_mem, fun j => ?_⟩
  refine Fin.lastCases ?_ ?_ j
  · rw [hashAll_last, ← hy_eq]
  · intro i
    rw [hashAll_castSucc, ← hf_eq i, hf_all i]

/-- Claim 1 (good edge count per hyperedge): for each `I ∈ Φ^{⊠ N}`, exactly `|S| * M^N`
    hash keys `ω = (v, u)` map every leg `I j` into `S mod M`. -/
private lemma card_omega_good_single
    {Φ : Finset (∀ j : Fin (m + 1), V j)}
    (α : ∀ j : Fin (m + 1), V j → ℤ)
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (N M : ℕ) [Fact (Nat.Prime M)] (hm : 1 ≤ m) (hm_ne : (m : ZMod M) ≠ 0)
    {S : Finset ℕ}
    (hS_bound : ∀ b ∈ S, m * b < M)
    (hS_free : ∀ (f : Fin m → ℕ) (y : ℕ), (∀ i : Fin m, f i ∈ S) → y ∈ S →
      (∑ i : Fin m, f i) = m * y → ∀ i : Fin m, f i = y)
    {I : ∀ j : Fin (m + 1), Fin N → V j} (hI : I ∈ hypergraphKronPow Φ N) :
    (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
      ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S.image (Nat.cast : ℕ → ZMod M))).card =
      S.card * M ^ N := by
  let S_Z := S.image (Nat.cast : ℕ → ZMod M)
  have hS_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left a hm) (hS_bound a ha)
    have hb_lt : b < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm) (hS_bound b hb)
    have hval := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hval
  have hbij :
      (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
        ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z)).card =
      (S ×ˢ (Finset.univ : Finset (Fin N → ZMod M))).card := by
    refine Finset.card_bij
      (fun (y_v : ℕ × (Fin N → ZMod M)) _ =>
        (y_v.2, fun i : Fin m =>
          (y_v.1 : ZMod M) - ∑ r : Fin N, y_v.2 r * (α i.castSucc (I i.castSucc r) : ZMod M)))
      ?_ ?_ ?_ |>.symm
    · intro ⟨y, v⟩ hyv
      have hy : y ∈ S := (Finset.mem_product.mp hyv).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      let u : Fin m → ZMod M :=
        fun i => (y : ZMod M) - ∑ r : Fin N, v r * (α i.castSucc (I i.castSucc r) : ZMod M)
      have hinit : ∀ i : Fin m, hashInit α N M i (v, u) (I i.castSucc) = (y : ZMod M) := by
        intro i
        simp [hashInit, u]
      refine Fin.lastCases ?_ ?_ j
      · rw [hashAll_last]
        have htight := sum_hashInit_eq_mul_hashLast α hα_sum N M hm_ne (v, u) hI
        simp_rw [hinit] at htight
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htight
        have hlast_eq : hashLast α N M (v, u) (I (Fin.last m)) = (y : ZMod M) :=
          mul_left_cancel₀ hm_ne htight.symm
        rw [hlast_eq]
        exact Finset.mem_image_of_mem _ hy
      · intro i
        rw [hashAll_castSucc, hinit i]
        exact Finset.mem_image_of_mem _ hy
    · intro ⟨y₁, v₁⟩ h₁ ⟨y₂, v₂⟩ h₂ heq
      rcases Prod.ext_iff.mp heq with ⟨hv_eq, hu_eq⟩
      dsimp at hv_eq hu_eq
      subst hv_eq
      have hy1 : y₁ ∈ S := (Finset.mem_product.mp h₁).1
      have hy2 : y₂ ∈ S := (Finset.mem_product.mp h₂).1
      have hi0 : (y₁ : ZMod M) = (y₂ : ZMod M) := by
        have h0 := congrFun hu_eq ⟨0, hm⟩
        exact sub_left_inj.mp h0
      exact Prod.ext (hS_inj hy1 hy2 hi0) rfl
    · intro ⟨v, u⟩ hω
      have hmem := (Finset.mem_filter.mp hω).2
      obtain ⟨y, hyS, hall⟩ :=
        hashAll_eq_const_of_mem_avgFree α hα_sum N M hm hm_ne hS_bound hS_free (v, u) hI hmem
      refine ⟨(y, v), Finset.mem_product.mpr ⟨hyS, Finset.mem_univ v⟩, Prod.ext rfl ?_⟩
      funext i
      have hi := hall i.castSucc
      rw [hashAll_castSucc] at hi
      unfold hashInit at hi
      exact (eq_sub_of_add_eq hi).symm
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi]
  simp [Finset.prod_const, Fintype.card_fin, ZMod.card]

/-- Empirical pair relation `R(I, I') ⊆ Φ × Φ` induced by two Kronecker hyperedges. -/
private def pairRel {k N : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    (I I' : ∀ j : Fin k, Fin N → V j) : Finset ((∀ j, V j) × (∀ j, V j)) :=
  Finset.univ.image (fun r : Fin N => ((fun j => I j r), (fun j => I' j r)))

/-- Linear map `L_{I, I'} : (Fin N → ZMod M) →ₗ (Fin (m+1) → ZMod M)` whose kernel characterizes
    hash collision on `(I, I')`. -/
private def pairDiffMap (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (I I' : ∀ j : Fin (m + 1), Fin N → V j) :
    (Fin N → ZMod M) →ₗ[ZMod M] (Fin (m + 1) → ZMod M) where
  toFun v j := ∑ r : Fin N, v r * (diffVecZ α ((fun i => I i r), (fun i => I' i r)) j : ZMod M)
  map_add' v₁ v₂ := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

omit [∀ j, Fintype (V j)] in
private lemma zmodDiffSpan_le_range_pairDiffMap
    (α : ∀ j : Fin (m + 1), V j → ℤ) (N M : ℕ) [Fact (Nat.Prime M)]
    (I I' : ∀ j : Fin (m + 1), Fin N → V j) :
    zmodDiffSpan α M (pairRel I I') ≤ LinearMap.range (pairDiffMap α N M I I') := by
  unfold zmodDiffSpan
  rw [Submodule.span_le]
  rintro w ⟨xy, hxy, hw⟩
  rcases Finset.mem_image.mp hxy with ⟨r, _, rfl⟩
  refine ⟨Pi.single r 1, ?_⟩
  funext j
  rw [hw j]
  simp [pairDiffMap, Pi.single_apply]

/-- Claim 2 (colliding pair count): for any colliding pair `(I, I')` in `Φ^{⊠ N}` sharing some
    coordinate `j₀`, at most `|S| * M^{N - r}` keys `ω` map both `I` and `I'` into `S`. -/
private lemma card_omega_pair_coll_le
    {Φ : Finset (∀ j : Fin (m + 1), V j)}
    (α : ∀ j : Fin (m + 1), V j → ℤ)
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (N M : ℕ) [Fact (Nat.Prime M)] (hm : 1 ≤ m) (hm_ne : (m : ZMod M) ≠ 0)
    {S : Finset ℕ}
    (hS_bound : ∀ b ∈ S, m * b < M)
    (hS_free : ∀ (f : Fin m → ℕ) (y : ℕ), (∀ i : Fin m, f i ∈ S) → y ∈ S →
      (∑ i : Fin m, f i) = m * y → ∀ i : Fin m, f i = y)
    {I I' : ∀ j : Fin (m + 1), Fin N → V j}
    (hI : I ∈ hypergraphKronPow Φ N) (hI' : I' ∈ hypergraphKronPow Φ N)
    (hshare : ∃ j₀ : Fin (m + 1), I j₀ = I' j₀)
    {r : ℕ} (hr_le_rank : r ≤ Module.finrank (ZMod M) (zmodDiffSpan α M (pairRel I I'))) :
    (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
      (∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S.image (Nat.cast : ℕ → ZMod M)) ∧
      (∀ j : Fin (m + 1), hashAll α N M ω j (I' j) ∈ S.image (Nat.cast : ℕ → ZMod M)))).card ≤
      S.card * M ^ (N - r) := by
  classical
  let S_Z : Finset (ZMod M) := S.image (Nat.cast : ℕ → ZMod M)
  let L := pairDiffMap α N M I I'
  let kerFin : Finset (Fin N → ZMod M) := Finset.univ.filter (fun v => v ∈ LinearMap.ker L)
  let goodPair := Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
      (∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z) ∧
      (∀ j : Fin (m + 1), hashAll α N M ω j (I' j) ∈ S_Z))
  have hcard_le : goodPair.card ≤ (S_Z ×ˢ kerFin).card := by
    refine Finset.card_le_card_of_injOn
      (fun ω => (hashAll α N M ω (Fin.last m) (I (Fin.last m)), ω.1)) ?_ ?_
    · intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with ⟨hmemI, hmemI'⟩
      obtain ⟨y₁, _, hallI⟩ :=
        hashAll_eq_const_of_mem_avgFree α hα_sum N M hm hm_ne hS_bound hS_free ω hI hmemI
      obtain ⟨y₂, _, hallI'⟩ :=
        hashAll_eq_const_of_mem_avgFree α hα_sum N M hm hm_ne hS_bound hS_free ω hI' hmemI'
      rcases hshare with ⟨j₀, hj₀⟩
      have hy_eq : (y₁ : ZMod M) = (y₂ : ZMod M) := by
        rw [← hallI j₀, hj₀, hallI' j₀]
      have hker_init : ∀ i : Fin m, L ω.1 i.castSucc = 0 := by
        intro i
        have hiI := hallI i.castSucc
        have hiI' := hallI' i.castSucc
        rw [hashAll_castSucc] at hiI hiI'
        have heq : hashInit α N M i ω (I i.castSucc) = hashInit α N M i ω (I' i.castSucc) :=
          hiI.trans (hy_eq.trans hiI'.symm)
        unfold hashInit at heq
        have hsum_eq :
            (∑ t : Fin N, ω.1 t * (α i.castSucc (I i.castSucc t) : ZMod M)) =
              ∑ t : Fin N, ω.1 t * (α i.castSucc (I' i.castSucc t) : ZMod M) :=
          add_left_cancel heq
        dsimp [L, pairDiffMap, diffVecZ]
        push_cast
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hsum_eq
      have hker : ω.1 ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker]
        funext j
        refine Fin.lastCases ?_ hker_init j
        have hI_phi := (Finset.mem_filter.mp hI).2
        have hI'_phi := (Finset.mem_filter.mp hI').2
        have hsum_all : (∑ j' : Fin (m + 1), L ω.1 j') = 0 := by
          dsimp [L, pairDiffMap]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [← Finset.mul_sum]
          have hzt : (∑ j' : Fin (m + 1), diffVecZ α ((fun i => I i t), (fun i => I' i t)) j') = 0 := by
            unfold diffVecZ
            rw [Finset.sum_sub_distrib, hα_sum _ (hI_phi t), hα_sum _ (hI'_phi t), sub_self]
          have hzm := congrArg (Int.cast (R := ZMod M)) hzt
          push_cast at hzm
          rw [hzm, mul_zero]
        rw [Fin.sum_univ_castSucc] at hsum_all
        simp_rw [hker_init] at hsum_all
        simpa using hsum_all
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hmemI (Fin.last m),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩⟩)
    · intro ω₁ hω₁ ω₂ hω₂ heq
      rcases Prod.ext_iff.mp heq with ⟨hlast_eq, hv_eq⟩
      dsimp at hlast_eq hv_eq
      have hmem₁ := (Finset.mem_filter.mp hω₁).2.1
      have hmem₂ := (Finset.mem_filter.mp hω₂).2.1
      obtain ⟨y₁, _, hall₁⟩ :=
        hashAll_eq_const_of_mem_avgFree α hα_sum N M hm hm_ne hS_bound hS_free ω₁ hI hmem₁
      obtain ⟨y₂, _, hall₂⟩ :=
        hashAll_eq_const_of_mem_avgFree α hα_sum N M hm hm_ne hS_bound hS_free ω₂ hI hmem₂
      have hy_eq : (y₁ : ZMod M) = (y₂ : ZMod M) := by
        rw [← hall₁ (Fin.last m), hlast_eq, hall₂ (Fin.last m)]
      apply Prod.ext hv_eq
      funext i
      have hi₁ := hall₁ i.castSucc
      have hi₂ := hall₂ i.castSucc
      rw [hashAll_castSucc] at hi₁ hi₂
      have heqi : hashInit α N M i ω₁ (I i.castSucc) = hashInit α N M i ω₂ (I i.castSucc) :=
        hi₁.trans (hy_eq.trans hi₂.symm)
      unfold hashInit at heqi
      rw [hv_eq] at heqi
      exact add_right_cancel heqi
  have hker_card : kerFin.card ≤ M ^ (N - r) := by
    have hcard_eq : kerFin.card = Fintype.card (LinearMap.ker L) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun v => ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
          invFun := fun v => ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq, Module.card_eq_pow_finrank (K := ZMod M) (V := LinearMap.ker L), ZMod.card]
    have hrank_add := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod M) (Fin N → ZMod M) = N := by simp
    rw [hdom] at hrank_add
    have hr_range : r ≤ Module.finrank (ZMod M) (LinearMap.range L) :=
      hr_le_rank.trans (Submodule.finrank_mono (zmodDiffSpan_le_range_pairDiffMap α N M I I'))
    have hker_le : Module.finrank (ZMod M) (LinearMap.ker L) ≤ N - r := by omega
    have hM_pos : 1 ≤ M := Nat.Prime.one_le (Fact.out : Nat.Prime M)
    exact Nat.pow_le_pow_right hM_pos hker_le
  calc goodPair.card
      ≤ (S_Z ×ˢ kerFin).card := hcard_le
    _ = S_Z.card * kerFin.card := Finset.card_product _ _
    _ ≤ S.card * M ^ (N - r) := Nat.mul_le_mul Finset.card_image_le hker_card

/-- Marginal type counts `t_marg j v = ∑_{x : x j = v} t x`. -/
private def margType {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} (t : Φ → ℕ) (j : Fin k) (v : V j) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : Φ => x.1 j = v), t x

private lemma sum_margType_eq {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} (t : Φ → ℕ) (j : Fin k) :
    (∑ v : V j, margType t j v) = ∑ x : Φ, t x := by
  unfold margType
  have hmaps : ((Finset.univ : Finset Φ) : Set Φ).MapsTo (fun x : Φ => x.1 j)
      ((Finset.univ : Finset (V j)) : Set (V j)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  exact Finset.sum_fiberwise_of_maps_to hmaps t

private lemma massOf_typeProb_eq_margType {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)]
    {Φ : Finset (∀ j, V j)} (t : Φ → ℕ) (N : ℕ) (j : Fin k) (v : V j) :
    massOf (fun x : Φ => (t x : ℝ) / (N : ℝ)) (fun x => x.1 j) v =
      (margType t j v : ℝ) / (N : ℝ) := by
  unfold massOf margType
  rw [← Finset.sum_div]
  push_cast
  rfl

/-- Grouping colliding pairs in `C_marg` by `R = pairRel I I'` and empirical pair type `q`. -/
private lemma card_coll_fiber_le
    {Φ : Finset (∀ j : Fin (m + 1), V j)}
    {N : ℕ} (hN : 1 ≤ N) {t : Φ → ℕ} (ht : (∑ x : Φ, t x) = N)
    (R : Finset ((∀ j, V j) × (∀ j, V j))) (hR_sub : (R : Set _) ⊆ (Φ ×ˢ Φ : Set _))
    (U : ℝ)
    (hU : ∀ Q : R → ℝ, InAVZCoupling Φ (fun x : Φ => (t x : ℝ) / (N : ℝ)) R Q → entBits Q id ≤ U) :
    let Ψ_marg := (hypergraphKronPow Φ N).filter (fun I => ∀ j, I j ∈ typeClass N (margType t j))
    let C_marg := (Ψ_marg ×ˢ Ψ_marg).filter (fun II' => II'.1 ≠ II'.2 ∧ ∃ j, II'.1 j = II'.2 j)
    ((C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card : ℝ) ≤
      ((N + 1 : ℝ) ^ (Φ.card * Φ.card)) * (2 : ℝ) ^ ((N : ℝ) * U) := by
  classical
  intro Ψ_marg C_marg
  let F_R := C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)
  let empCount : ((∀ j, Fin N → V j) × (∀ j, Fin N → V j)) → (R → ℕ) :=
    fun II' xy => (Finset.univ.filter (fun r : Fin N =>
      ((fun j => II'.1 j r), (fun j => II'.2 j r)) = xy.1)).card
  have hmaps : (F_R : Set _).MapsTo empCount (Finset.piAntidiag (Finset.univ : Finset R) N) := by
    intro II' hII'
    have hrel : pairRel II'.1 II'.2 = R := (Finset.mem_filter.mp hII').2
    refine Finset.mem_coe.mpr (Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩)
    let φ : Fin N → R := fun r =>
      ⟨((fun j => II'.1 j r), (fun j => II'.2 j r)),
        hrel ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
    have hmaps_r : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).MapsTo φ
        ((Finset.univ : Finset R) : Set R) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps_r
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp [empCount, φ]
    congr 1
    ext r
    simp [Subtype.ext_iff]
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ q ∈ Finset.piAntidiag (Finset.univ : Finset R) N,
      ((F_R.filter (fun II' => empCount II' = q)).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * U) := by
    intro q hq
    by_cases hne : (F_R.filter (fun II' => empCount II' = q)).Nonempty
    · rcases hne with ⟨II₀, hII₀⟩
      have hII₀_F : II₀ ∈ F_R := (Finset.mem_filter.mp hII₀).1
      have hII₀_q : empCount II₀ = q := (Finset.mem_filter.mp hII₀).2
      have hII₀_C : II₀ ∈ C_marg := (Finset.mem_filter.mp hII₀_F).1
      have hII₀_R : pairRel II₀.1 II₀.2 = R := (Finset.mem_filter.mp hII₀_F).2
      have hII₀_1 : II₀.1 ∈ Ψ_marg := (Finset.mem_product.mp (Finset.mem_filter.mp hII₀_C).1).1
      have hII₀_2 : II₀.2 ∈ Ψ_marg := (Finset.mem_product.mp (Finset.mem_filter.mp hII₀_C).1).2
      have hq_sum : (∑ xy : R, q xy) = N := (Finset.mem_piAntidiag.mp hq).1
      -- Show `Q' := q / N` is a valid AVZ coupling for `t / N` on `R`
      let Q' : R → ℝ := fun xy => (q xy : ℝ) / (N : ℝ)
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hQ'_prob : IsProb Q' := by
        refine ⟨fun xy => div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_⟩
        simp only [Q', ← Finset.sum_div]
        have hcast : (∑ xy : R, (q xy : ℝ)) = (N : ℝ) := by exact_mod_cast hq_sum
        rw [hcast, div_self (ne_of_gt hN_pos)]
      have hQ'_coup : InAVZCoupling Φ (fun x : Φ => (t x : ℝ) / (N : ℝ)) R Q' := by
        refine ⟨hQ'_prob, fun j v => ?_⟩
        rw [massOf_typeProb_eq_margType]
        let φ₀ : Fin N → R := fun r =>
          ⟨((fun i => II₀.1 i r), (fun i => II₀.2 i r)),
            hII₀_R ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
        have hcnt_eq : ∀ xy : R, q xy = (Finset.univ.filter (fun r : Fin N => φ₀ r = xy)).card := by
          intro xy
          rw [← hII₀_q]
          dsimp [empCount, φ₀]
          congr 1
          ext r
          simp [Subtype.ext_iff]
        have hmarg1 : (∑ xy ∈ Finset.univ.filter (fun xy : R => xy.1.1 j = v), q xy) = margType t j v := by
          have hmaps1 :
              ((Finset.univ.filter (fun r : Fin N => II₀.1 j r = v) : Finset (Fin N)) : Set (Fin N)).MapsTo
                φ₀ (Finset.univ.filter (fun xy : R => xy.1.1 j = v)) := by
            intro r hr
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          have hfib := Finset.card_eq_sum_card_fiberwise hmaps1
          have hLHS : (Finset.univ.filter (fun r : Fin N => II₀.1 j r = v)).card = margType t j v :=
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hII₀_1).2 j)).2 v
          rw [← hLHS, hfib]
          refine Finset.sum_congr rfl fun xy hxy => ?_
          rw [hcnt_eq xy]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact ⟨by
              have := congrArg (fun z : R => z.1.1 j) h
              simpa [φ₀, (Finset.mem_filter.mp hxy).2] using this, h⟩
          · exact fun h => h.2
        have hmarg2 : (∑ xy ∈ Finset.univ.filter (fun xy : R => xy.1.2 j = v), q xy) = margType t j v := by
          have hmaps2 :
              ((Finset.univ.filter (fun r : Fin N => II₀.2 j r = v) : Finset (Fin N)) : Set (Fin N)).MapsTo
                φ₀ (Finset.univ.filter (fun xy : R => xy.1.2 j = v)) := by
            intro r hr
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          have hfib := Finset.card_eq_sum_card_fiberwise hmaps2
          have hLHS : (Finset.univ.filter (fun r : Fin N => II₀.2 j r = v)).card = margType t j v :=
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hII₀_2).2 j)).2 v
          rw [← hLHS, hfib]
          refine Finset.sum_congr rfl fun xy hxy => ?_
          rw [hcnt_eq xy]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact ⟨by
              have := congrArg (fun z : R => z.1.2 j) h
              simpa [φ₀, (Finset.mem_filter.mp hxy).2] using this, h⟩
          · exact fun h => h.2
        constructor
        · unfold massOf
          simp only [Q', ← Finset.sum_div]
          have hcast : (∑ xy ∈ Finset.univ.filter (fun xy : R => xy.1.1 j = v), (q xy : ℝ)) =
              (margType t j v : ℝ) := by exact_mod_cast hmarg1
          rw [hcast]
        · unfold massOf
          simp only [Q', ← Finset.sum_div]
          have hcast : (∑ xy ∈ Finset.univ.filter (fun xy : R => xy.1.2 j = v), (q xy : ℝ)) =
              (margType t j v : ℝ) := by exact_mod_cast hmarg2
          rw [hcast]
      have hent_le : entBits Q' id ≤ U := hU Q' hQ'_coup
      -- Inject `F_R.filter (empCount = q)` into `typeClass N q`
      have hcard_inj : (F_R.filter (fun II' => empCount II' = q)).card ≤ (typeClass N q).card := by
        let toSeq : ((∀ j, Fin N → V j) × (∀ j, Fin N → V j)) → (Fin N → R) :=
          fun II' r =>
            if h : ((fun j => II'.1 j r), (fun j => II'.2 j r)) ∈ R then
              ⟨((fun j => II'.1 j r), (fun j => II'.2 j r)), h⟩
            else ⟨((fun j => II₀.1 j r), (fun j => II₀.2 j r)),
              hII₀_R ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
        refine Finset.card_le_card_of_injOn toSeq ?_ ?_
        · intro II' hII'
          have hR' : pairRel II'.1 II'.2 = R := (Finset.mem_filter.mp (Finset.mem_filter.mp hII').1).2
          have hq' : empCount II' = q := (Finset.mem_filter.mp hII').2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun xy => ?_⟩)
          rw [← hq']
          dsimp only [empCount]
          congr 1
          ext r
          have hmem_r : ((fun j => II'.1 j r), (fun j => II'.2 j r)) ∈ R :=
            hR' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
          have h_if : toSeq II' r = ⟨((fun j => II'.1 j r), (fun j => II'.2 j r)), hmem_r⟩ := by
            dsimp only [toSeq]
            exact dite_eq_left hmem_r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [h_if, Subtype.ext_iff]
        · intro II₁ h₁ II₂ h₂ heq
          have hR₁ : pairRel II₁.1 II₁.2 = R := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
          have hR₂ : pairRel II₂.1 II₂.2 = R := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
          apply Prod.ext <;> funext j r
          · have hr := congrArg Subtype.val (congrFun heq r)
            have hm₁ : ((fun i => II₁.1 i r), (fun i => II₁.2 i r)) ∈ R :=
              hR₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have hm₂ : ((fun i => II₂.1 i r), (fun i => II₂.2 i r)) ∈ R :=
              hR₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have h1_if : (toSeq II₁ r).1 = ((fun i => II₁.1 i r), (fun i => II₁.2 i r)) := by
              dsimp only [toSeq]; rw [dite_eq_left hm₁]
            have h2_if : (toSeq II₂ r).1 = ((fun i => II₂.1 i r), (fun i => II₂.2 i r)) := by
              dsimp only [toSeq]; rw [dite_eq_left hm₂]
            rw [h1_if, h2_if] at hr
            exact congrFun (congrArg Prod.fst hr) j
          · have hr := congrArg Subtype.val (congrFun heq r)
            have hm₁ : ((fun i => II₁.1 i r), (fun i => II₁.2 i r)) ∈ R :=
              hR₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have hm₂ : ((fun i => II₂.1 i r), (fun i => II₂.2 i r)) ∈ R :=
              hR₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have h1_if : (toSeq II₁ r).1 = ((fun i => II₁.1 i r), (fun i => II₁.2 i r)) := by
              dsimp only [toSeq]; rw [dite_eq_left hm₁]
            have h2_if : (toSeq II₂ r).1 = ((fun i => II₂.1 i r), (fun i => II₂.2 i r)) := by
              dsimp only [toSeq]; rw [dite_eq_left hm₂]
            rw [h1_if, h2_if] at hr
            exact congrFun (congrArg Prod.snd hr) j
      have hcard_r : ((F_R.filter (fun II' => empCount II' = q)).card : ℝ) ≤ ((typeClass N q).card : ℝ) := by
        exact_mod_cast hcard_inj
      have htype_ub := card_typeClass_le_two_rpow_entBits hN hq_sum
      calc ((F_R.filter (fun II' => empCount II' = q)).card : ℝ)
          ≤ ((typeClass N q).card : ℝ) := hcard_r
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * entBits Q' id) := htype_ub
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * U) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hent_le (Nat.cast_nonneg N))
    · have hemp : F_R.filter (fun II' => empCount II' = q) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hR_card_le : R.card ≤ Φ.card * Φ.card := by
    have hsub_fin : R ⊆ Φ ×ˢ Φ := fun xy hxy => Finset.mem_product.mpr (Set.mem_prod.mp (hR_sub hxy))
    simpa [Finset.card_product] using Finset.card_le_card hsub_fin
  have hpi_le : ((Finset.piAntidiag (Finset.univ : Finset R) N).card : ℝ) ≤
      (N + 1 : ℝ) ^ (Φ.card * Φ.card) := by
    have hnat : (Finset.piAntidiag (Finset.univ : Finset R) N).card ≤ (N + 1) ^ (Φ.card * Φ.card) :=
      (card_piAntidiag_univ_le (Ω := R) N).trans (by
        rw [Fintype.card_coe]
        exact Nat.pow_le_pow_right (by omega) hR_card_le)
    exact_mod_cast hnat
  calc (F_R.card : ℝ)
      = ∑ q ∈ Finset.piAntidiag (Finset.univ : Finset R) N,
          ((F_R.filter (fun II' => empCount II' = q)).card : ℝ) := by exact_mod_cast hpart
    _ ≤ ∑ _q ∈ Finset.piAntidiag (Finset.univ : Finset R) N, (2 : ℝ) ^ ((N : ℝ) * U) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.piAntidiag (Finset.univ : Finset R) N).card : ℝ) * (2 : ℝ) ^ ((N : ℝ) * U) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℝ) ^ (Φ.card * Φ.card)) * (2 : ℝ) ^ ((N : ℝ) * U) :=
        mul_le_mul_of_nonneg_right hpi_le (by positivity)

end ModularHash

/-! ## Section 4: Asymptotic Estimates & Unconditional Proof of `AVZTheorem3General` -/

section LimitAssembly

/-- Self-contained polynomial-vs-exponential bound: for any `C : ℝ`, `D : ℕ`, `c > 0`,
    eventually `C * (N + 1)^D ≤ 2^{c * N}`. -/
private lemma eventually_const_mul_pow_le_two_rpow (C : ℝ) (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop, C * ((N : ℝ) + 1) ^ D ≤ (2 : ℝ) ^ (c * (N : ℝ)) := by
  let a : ℝ := c * Real.log 2 / ((D + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := div_pos (mul_pos hc (Real.log_pos (by norm_num))) (Nat.cast_pos.mpr (Nat.succ_pos D))
  have ha_pow_pos : 0 < a ^ (D + 1) := pow_pos ha_pos (D + 1)
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C' * (2 : ℝ) ^ D / a ^ (D + 1) + 1)
  refine (Filter.eventually_ge_atTop (max N₀ 1)).mono fun N hN => ?_
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_gt : C' * (2 : ℝ) ^ D / a ^ (D + 1) < (N : ℝ) := by
    have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    linarith
  have h1 : C * ((N : ℝ) + 1) ^ D ≤ C' * (2 * (N : ℝ)) ^ D := by
    have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hpow : ((N : ℝ) + 1) ^ D ≤ (2 * (N : ℝ)) ^ D :=
      pow_le_pow_left₀ (by positivity) hN1_le D
    calc C * ((N : ℝ) + 1) ^ D
        ≤ C' * ((N : ℝ) + 1) ^ D := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ C' * (2 * (N : ℝ)) ^ D := mul_le_mul_of_nonneg_left hpow hC'_nonneg
  have h2 : C' * (2 * (N : ℝ)) ^ D ≤ (a * (N : ℝ)) ^ (D + 1) := by
    rw [mul_pow, mul_pow, pow_succ (N : ℝ), ← mul_assoc]
    have hmul : C' * (2 : ℝ) ^ D ≤ a ^ (D + 1) * (N : ℝ) := by
      have h := (div_lt_iff₀ ha_pow_pos).mp hN_gt
      linarith
    calc C' * (2 : ℝ) ^ D * (N : ℝ) ^ D
        ≤ (a ^ (D + 1) * (N : ℝ)) * (N : ℝ) ^ D := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = a ^ (D + 1) * ((N : ℝ) ^ D * (N : ℝ)) := by ring
  have h3 : (a * (N : ℝ)) ^ (D + 1) ≤ (1 + a * (N : ℝ)) ^ (D + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (D + 1)
  have h4 : (1 + a * (N : ℝ)) ^ (D + 1) ≤ (2 : ℝ) ^ (c * (N : ℝ)) := by
    have hexp_le : 1 + a * (N : ℝ) ≤ Real.exp (a * (N : ℝ)) := by
      linarith [Real.add_one_le_exp (a * (N : ℝ))]
    calc (1 + a * (N : ℝ)) ^ (D + 1)
        ≤ (Real.exp (a * (N : ℝ))) ^ (D + 1) := pow_le_pow_left₀ (by positivity) hexp_le (D + 1)
      _ = Real.exp (((D + 1 : ℕ) : ℝ) * (a * (N : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Real.log 2 * (c * (N : ℝ))) := by
          congr 1
          dsimp only [a]
          have hD_ne : ((D + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
          field_simp [hD_ne]
      _ = (2 : ℝ) ^ (c * (N : ℝ)) := (Real.rpow_def_of_pos (by norm_num) _).symm
  exact h1.trans (h2.trans (h3.trans h4))

/-- Fixed-`(N, M, S, t)` hash-averaging and connected-component pruning lower bound on
    `hypergraphSubrank (hypergraphKronPow Φ N)`. -/
private lemma hash_averaging_lower_bound {m : ℕ} (hm1 : 1 ≤ m)
    {V : Fin (m + 1) → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) [DecidablePred (InAVZRel Φ)]
    (α : ∀ j : Fin (m + 1), V j → ℤ)
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (N M : ℕ) [Fact (Nat.Prime M)] (hN1 : 1 ≤ N) (hN_m1 : m + 1 ≤ N) (hm_ne_M : (m : ZMod M) ≠ 0)
    (S : Finset ℕ) (hS_bound : ∀ b ∈ S, m * b < M)
    (hS_free : ∀ (f : Fin m → ℕ) (y : ℕ), (∀ r : Fin m, f r ∈ S) → y ∈ S →
      (∑ r : Fin m, f r) = m * y → ∀ r : Fin m, f r = y)
    (t : Φ → ℕ) (ht_sum : (∑ x : Φ, t x) = N)
    (H_base μ δ : ℝ)
    (hN_ent : H_base - δ / 4 ≤ entBits (fun x : Φ => (t x : ℝ) / (N : ℝ)) id)
    (h2μN_lt_M : (2 : ℝ) ^ (μ * (N : ℝ)) < (M : ℝ))
    (hM_rank : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      avzDiffRank α R ≤ Module.finrank (ZMod M) (zmodDiffSpan α M R))
    (hpert : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ Q' : R → ℝ, InAVZCoupling Φ (fun x : Φ => (t x : ℝ) / (N : ℝ)) R Q' →
        entBits Q' id ≤ H_base + (avzDiffRank α R : ℝ) * μ - δ / 2)
    (hN_coll : 2 * (((Φ ×ˢ Φ).powerset.filter (InAVZRel Φ)).card : ℝ) *
        ((N : ℝ) + 1) ^ (Φ.card * Φ.card + Φ.card) ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ))) :
    ((S.card : ℝ) / (2 * (M : ℝ) ^ m * ((N : ℝ) + 1) ^ Φ.card)) *
      (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) ≤
      (hypergraphSubrank (hypergraphKronPow Φ N) : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime M).pos
  let rels : Finset (Finset ((∀ j, V j) × (∀ j, V j))) :=
    (Φ ×ˢ Φ).powerset.filter (InAVZRel Φ)
  let flipKron : (Fin N → Φ) ↪ (∀ j : Fin (m + 1), Fin N → V j) :=
    { toFun := fun s j r => (s r).1 j
      inj' := fun s₁ s₂ h => by
        funext r
        apply Subtype.ext
        funext j
        exact congrFun (congrFun h j) r }
  let Ψ_N : Finset (∀ j : Fin (m + 1), Fin N → V j) := (typeClass N t).map flipKron
  let Ψ_marg : Finset (∀ j : Fin (m + 1), Fin N → V j) :=
    (hypergraphKronPow Φ N).filter (fun I => ∀ j, I j ∈ typeClass N (margType t j))
  have hΨ_N_sub : Ψ_N ⊆ Ψ_marg := by
    intro I hI
    rcases Finset.mem_map.mp hI with ⟨s, hs, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => (s r).2⟩, fun j => ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
    have hmaps : ((Finset.univ.filter (fun r : Fin N => (s r).1 j = v) : Finset (Fin N)) : Set (Fin N)).MapsTo
        s (Finset.univ.filter (fun x : Φ => x.1 j = v)) := by
      intro r hr
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    change (Finset.univ.filter (fun r : Fin N => (s r).1 j = v)).card = margType t j v
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    unfold margType
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.mp hs).2 x]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, (Finset.mem_filter.mp hx).2], h⟩⟩
  let S_Z : Finset (ZMod M) := S.image (Nat.cast : ℕ → ZMod M)
  let Ψ_marg' : ((Fin N → ZMod M) × (Fin m → ZMod M)) → Finset (∀ j : Fin (m + 1), Fin N → V j) :=
    fun ω => (hypergraphKronPow Φ N).filter
      (fun I => ∀ j : Fin (m + 1), I j ∈ typeClass N (margType t j) ∧ hashAll α N M ω j (I j) ∈ S_Z)
  let C_marg' : ((Fin N → ZMod M) × (Fin m → ZMod M)) →
      Finset ((∀ j : Fin (m + 1), Fin N → V j) × (∀ j : Fin (m + 1), Fin N → V j)) :=
    fun ω => (Ψ_marg' ω ×ˢ Ψ_marg' ω).filter (fun II' => II'.1 ≠ II'.2 ∧ ∃ j, II'.1 j = II'.2 j)
  let C_marg := (Ψ_marg ×ˢ Ψ_marg).filter (fun II' => II'.1 ≠ II'.2 ∧ ∃ j, II'.1 j = II'.2 j)
  -- Claim 1 lower bound on `∑ ω, (Ψ_marg' ω).card`
  have hsum_good_ge : (Ψ_N.card * (S.card * M ^ N) : ℕ) ≤
      ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (Ψ_marg' ω).card := by
    let Ψ_joint' : ((Fin N → ZMod M) × (Fin m → ZMod M)) → Finset (∀ j : Fin (m + 1), Fin N → V j) :=
      fun ω => Ψ_N.filter (fun I => ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z)
    have hsub_ω : ∀ ω, (Ψ_joint' ω).card ≤ (Ψ_marg' ω).card := by
      intro ω
      refine Finset.card_le_card fun I hI => ?_
      rcases Finset.mem_filter.mp hI with ⟨hI_N, hI_hash⟩
      have hI_marg := hΨ_N_sub hI_N
      rcases Finset.mem_filter.mp hI_marg with ⟨hI_kron, hI_type⟩
      exact Finset.mem_filter.mpr ⟨hI_kron, fun j => ⟨hI_type j, hI_hash j⟩⟩
    have hdouble :
        (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (Ψ_joint' ω).card) =
          ∑ I ∈ Ψ_N, (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
            ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z)).card := by
      dsimp only [Ψ_joint']
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsingle : ∀ I ∈ Ψ_N,
        (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
          ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z)).card = S.card * M ^ N :=
      fun I hI => card_omega_good_single α hα_sum N M hm1 hm_ne_M hS_bound hS_free
        (Finset.mem_filter.mp (hΨ_N_sub hI)).1
    calc Ψ_N.card * (S.card * M ^ N)
        = ∑ _I ∈ Ψ_N, S.card * M ^ N := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ I ∈ Ψ_N, (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
            ∀ j : Fin (m + 1), hashAll α N M ω j (I j) ∈ S_Z)).card :=
          Finset.sum_congr rfl fun I hI => (hsingle I hI).symm
      _ = ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (Ψ_joint' ω).card := hdouble.symm
      _ ≤ ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (Ψ_marg' ω).card :=
          Finset.sum_le_sum fun ω _ => hsub_ω ω
  have hΨ_N_card_lb :
      (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card ≤ (Ψ_N.card : ℝ) := by
    have hcard_eq : Ψ_N.card = (typeClass N t).card := Finset.card_map flipKron
    rw [hcard_eq]
    have hlb := two_rpow_entBits_le_poly_mul_card_typeClass hN1 ht_sum
    have hcard_coe : Fintype.card Φ = Φ.card := Fintype.card_coe Φ
    rw [hcard_coe] at hlb
    have hpoly_pos : 0 < ((N : ℝ) + 1) ^ Φ.card := by positivity
    rw [div_le_iff₀ hpoly_pos]
    have hexp_le : (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) ≤
        (2 : ℝ) ^ ((N : ℝ) * entBits (fun x : Φ => (t x : ℝ) / (N : ℝ)) id) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hN_ent (Nat.cast_nonneg N))
    exact (hexp_le.trans hlb).trans_eq (mul_comm _ _)
  have hsum_good_real :
      ((S.card : ℝ) * (M : ℝ) ^ N) *
        ((2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card) ≤
      ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((Ψ_marg' ω).card : ℝ) := by
    have h1 : (Ψ_N.card : ℝ) * ((S.card : ℝ) * (M : ℝ) ^ N) ≤
        ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((Ψ_marg' ω).card : ℝ) := by
      exact_mod_cast hsum_good_ge
    calc ((S.card : ℝ) * (M : ℝ) ^ N) *
          ((2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card)
        ≤ ((S.card : ℝ) * (M : ℝ) ^ N) * (Ψ_N.card : ℝ) :=
          mul_le_mul_of_nonneg_left hΨ_N_card_lb (by positivity)
      _ = (Ψ_N.card : ℝ) * ((S.card : ℝ) * (M : ℝ) ^ N) := by ring
      _ ≤ ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((Ψ_marg' ω).card : ℝ) := h1
  -- Claim 2 upper bound on `∑ ω, (C_marg' ω).card`
  have hdouble_coll :
      (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (C_marg' ω).card) =
        ∑ II' ∈ C_marg, (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
          (∀ j : Fin (m + 1), hashAll α N M ω j (II'.1 j) ∈ S_Z) ∧
          (∀ j : Fin (m + 1), hashAll α N M ω j (II'.2 j) ∈ S_Z))).card := by
    have heq_filter : ∀ ω, C_marg' ω = C_marg.filter (fun II' =>
        (∀ j : Fin (m + 1), hashAll α N M ω j (II'.1 j) ∈ S_Z) ∧
        (∀ j : Fin (m + 1), hashAll α N M ω j (II'.2 j) ∈ S_Z)) := by
      intro ω
      ext ⟨I, I'⟩
      simp only [C_marg', C_marg, Ψ_marg', Ψ_marg, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hI1, hI2⟩, ⟨hI'1, hI'2⟩⟩, hne, hsh⟩
        exact ⟨⟨⟨⟨hI1, fun j => (hI2 j).1⟩, ⟨hI'1, fun j => (hI'2 j).1⟩⟩, hne, hsh⟩,
          ⟨fun j => (hI2 j).2, fun j => (hI'2 j).2⟩⟩
      · rintro ⟨⟨⟨⟨hI1, hI2⟩, ⟨hI'1, hI'2⟩⟩, hne, hsh⟩, ⟨hh1, hh2⟩⟩
        exact ⟨⟨⟨hI1, fun j => ⟨hI2 j, hh1 j⟩⟩, ⟨hI'1, fun j => ⟨hI'2 j, hh2 j⟩⟩⟩, hne, hsh⟩
    simp_rw [heq_filter, Finset.card_filter]
    exact Finset.sum_comm
  have hmaps_rel : (C_marg : Set ((∀ j : Fin (m + 1), Fin N → V j) × (∀ j : Fin (m + 1), Fin N → V j))).MapsTo
      (fun II' => pairRel II'.1 II'.2) (rels : Set _) := by
    intro ⟨I, I'⟩ hII'
    rcases Finset.mem_filter.mp hII' with ⟨hprod, hne, j₀, hj₀⟩
    have hI_kron : I ∈ hypergraphKronPow Φ N := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1
    have hI'_kron : I' ∈ hypergraphKronPow Φ N := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).1
    have hsub_R : pairRel I I' ⊆ Φ ×ˢ Φ := by
      intro xy hxy
      rcases Finset.mem_image.mp hxy with ⟨r, _, rfl⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hI_kron).2 r, (Finset.mem_filter.mp hI'_kron).2 r⟩
    have hrel : InAVZRel Φ (pairRel I I') := by
      refine ⟨fun xy hxy => Set.mem_prod.mpr (Finset.mem_product.mp (hsub_R hxy)), ?_, ⟨j₀, ?_⟩⟩
      · have hex : ∃ r : Fin N, (fun j => I j r) ≠ (fun j => I' j r) := by
          by_contra hall
          apply hne
          funext j r
          have hr : (fun i => I i r) = (fun i => I' i r) := by
            by_contra hnr
            exact hall ⟨r, hnr⟩
          exact congrFun hr j
        rcases hex with ⟨r, hr⟩
        exact ⟨((fun j => I j r), (fun j => I' j r)),
          Finset.mem_image_of_mem _ (Finset.mem_univ r), hr⟩
      · intro xy hxy
        rcases Finset.mem_image.mp hxy with ⟨r, _, rfl⟩
        exact congrFun hj₀ r
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_R, hrel⟩)
  have hsum_coll_real :
      (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((C_marg' ω).card : ℝ)) ≤
        ((S.card : ℝ) * (M : ℝ) ^ N) *
          ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
            (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) := by
    have hnat_bound :
        (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (C_marg' ω).card) ≤
          ∑ R ∈ rels, (C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card *
            (S.card * M ^ (N - avzDiffRank α R)) := by
      rw [hdouble_coll, ← Finset.sum_fiberwise_of_maps_to hmaps_rel]
      refine Finset.sum_le_sum fun R hR_mem => ?_
      have hR : InAVZRel Φ R := (Finset.mem_filter.mp hR_mem).2
      have hrank_M : avzDiffRank α R ≤ Module.finrank (ZMod M) (zmodDiffSpan α M R) := hM_rank R hR
      calc (∑ II' ∈ C_marg.filter (fun II' => pairRel II'.1 II'.2 = R),
              (Finset.univ.filter (fun ω : (Fin N → ZMod M) × (Fin m → ZMod M) =>
                (∀ j : Fin (m + 1), hashAll α N M ω j (II'.1 j) ∈ S_Z) ∧
                (∀ j : Fin (m + 1), hashAll α N M ω j (II'.2 j) ∈ S_Z))).card)
          ≤ ∑ _II' ∈ C_marg.filter (fun II' => pairRel II'.1 II'.2 = R),
              S.card * M ^ (N - avzDiffRank α R) := by
            refine Finset.sum_le_sum fun II' hII' => ?_
            rcases Finset.mem_filter.mp hII' with ⟨hC, hrel_eq⟩
            rcases Finset.mem_filter.mp hC with ⟨hprod, _, hsh⟩
            have hI_kron := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1
            have hI'_kron := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).1
            have hr_rank' : avzDiffRank α R ≤
                Module.finrank (ZMod M) (zmodDiffSpan α M (pairRel II'.1 II'.2)) :=
              hrel_eq.symm ▸ hrank_M
            exact card_omega_pair_coll_le α hα_sum N M hm1 hm_ne_M hS_bound hS_free
              hI_kron hI'_kron hsh hr_rank'
        _ = (C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card *
              (S.card * M ^ (N - avzDiffRank α R)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hreal_bound :
        (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((C_marg' ω).card : ℝ)) ≤
          ∑ R ∈ rels, ((C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card : ℝ) *
            ((S.card : ℝ) * (M : ℝ) ^ (N - avzDiffRank α R)) := by
      exact_mod_cast hnat_bound
    refine hreal_bound.trans ?_
    have hR_term : ∀ R ∈ rels,
        ((C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card : ℝ) *
          ((S.card : ℝ) * (M : ℝ) ^ (N - avzDiffRank α R)) ≤
        ((S.card : ℝ) * (M : ℝ) ^ N) *
          (((N : ℝ) + 1) ^ (Φ.card * Φ.card) * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) := by
      intro R hR_mem
      have hR : InAVZRel Φ R := (Finset.mem_filter.mp hR_mem).2
      have hfib_le := card_coll_fiber_le hN1 ht_sum R hR.1
        (H_base + (avzDiffRank α R : ℝ) * μ - δ / 2) (hpert R hR)
      have hr_le_N : avzDiffRank α R ≤ N := (avzDiffRank_le_dim α R).trans hN_m1
      have hM_split : (M : ℝ) ^ (N - avzDiffRank α R) = (M : ℝ) ^ N / (M : ℝ) ^ (avzDiffRank α R) := by
        rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hM_pos)), ← pow_add, Nat.sub_add_cancel hr_le_N]
      have hM_r_ge : (2 : ℝ) ^ ((avzDiffRank α R : ℝ) * (μ * (N : ℝ))) ≤ (M : ℝ) ^ (avzDiffRank α R) := by
        calc (2 : ℝ) ^ ((avzDiffRank α R : ℝ) * (μ * (N : ℝ)))
            = ((2 : ℝ) ^ (μ * (N : ℝ))) ^ (avzDiffRank α R) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
          _ ≤ (M : ℝ) ^ (avzDiffRank α R) :=
              pow_le_pow_left₀ (by positivity) (le_of_lt h2μN_lt_M) _
      have hexp_cancel :
          (2 : ℝ) ^ ((N : ℝ) * (H_base + (avzDiffRank α R : ℝ) * μ - δ / 2)) /
            (2 : ℝ) ^ ((avzDiffRank α R : ℝ) * (μ * (N : ℝ))) =
          (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)) := by
        rw [← Real.rpow_sub (by norm_num)]
        congr 1; ring
      have hdiv_le :
          (2 : ℝ) ^ ((N : ℝ) * (H_base + (avzDiffRank α R : ℝ) * μ - δ / 2)) *
            (M : ℝ) ^ (N - avzDiffRank α R) ≤
          (M : ℝ) ^ N * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)) := by
        rw [hM_split, mul_div_assoc', mul_comm ((2 : ℝ) ^ _), mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hexp_cancel]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM_r_ge
      calc ((C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card : ℝ) *
            ((S.card : ℝ) * (M : ℝ) ^ (N - avzDiffRank α R))
          ≤ (((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
              (2 : ℝ) ^ ((N : ℝ) * (H_base + (avzDiffRank α R : ℝ) * μ - δ / 2))) *
            ((S.card : ℝ) * (M : ℝ) ^ (N - avzDiffRank α R)) :=
            mul_le_mul_of_nonneg_right hfib_le (by positivity)
        _ = (S.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
            ((2 : ℝ) ^ ((N : ℝ) * (H_base + (avzDiffRank α R : ℝ) * μ - δ / 2)) *
              (M : ℝ) ^ (N - avzDiffRank α R)) := by ring
        _ ≤ (S.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
            ((M : ℝ) ^ N * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = ((S.card : ℝ) * (M : ℝ) ^ N) *
            (((N : ℝ) + 1) ^ (Φ.card * Φ.card) * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) := by ring
    calc (∑ R ∈ rels, ((C_marg.filter (fun II' => pairRel II'.1 II'.2 = R)).card : ℝ) *
            ((S.card : ℝ) * (M : ℝ) ^ (N - avzDiffRank α R)))
        ≤ ∑ _R ∈ rels, ((S.card : ℝ) * (M : ℝ) ^ N) *
            (((N : ℝ) + 1) ^ (Φ.card * Φ.card) * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) :=
          Finset.sum_le_sum hR_term
      _ = (rels.card : ℝ) * (((S.card : ℝ) * (M : ℝ) ^ N) *
            (((N : ℝ) + 1) ^ (Φ.card * Φ.card) * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((S.card : ℝ) * (M : ℝ) ^ N) *
            ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
              (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) := by ring
  -- Compare collision sum to `(1/2)` of good sum
  have hcoll_le_half :
      2 * (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((C_marg' ω).card : ℝ)) ≤
        ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((Ψ_marg' ω).card : ℝ) := by
    have hpoly_pos : 0 < ((N : ℝ) + 1) ^ Φ.card := by positivity
    have hratio :
        2 * ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
          (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) ≤
        (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card := by
      rw [le_div_iff₀ hpoly_pos]
      have hcomb :
          2 * ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
            (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))) * ((N : ℝ) + 1) ^ Φ.card =
          (2 * (rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card + Φ.card)) *
            (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)) := by
        rw [pow_add]; ring
      rw [hcomb]
      calc (2 * (rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card + Φ.card)) *
            (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2))
          ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)) :=
            mul_le_mul_of_nonneg_right hN_coll (by positivity)
        _ = (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
    calc 2 * (∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((C_marg' ω).card : ℝ))
        ≤ 2 * (((S.card : ℝ) * (M : ℝ) ^ N) *
            ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
              (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)))) :=
          mul_le_mul_of_nonneg_left hsum_coll_real (by norm_num)
      _ = ((S.card : ℝ) * (M : ℝ) ^ N) *
            (2 * ((rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card) *
              (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 2)))) := by ring
      _ ≤ ((S.card : ℝ) * (M : ℝ) ^ N) *
            ((2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), ((Ψ_marg' ω).card : ℝ) := hsum_good_real
  -- Averaging over `ω` and connected-component pruning
  have hcard_omega :
      (Fintype.card ((Fin N → ZMod M) × (Fin m → ZMod M)) : ℝ) = (M : ℝ) ^ N * (M : ℝ) ^ m := by
    simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, ZMod.card]
  have hsum_diff :
      (1 / 2 : ℝ) * (((S.card : ℝ) * (M : ℝ) ^ N) *
        ((2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card)) ≤
      ∑ ω : (Fin N → ZMod M) × (Fin m → ZMod M), (((Ψ_marg' ω).card : ℝ) - ((C_marg' ω).card : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hex_ω : ∃ ω₀ : (Fin N → ZMod M) × (Fin m → ZMod M),
      ((S.card : ℝ) / (2 * (M : ℝ) ^ m * ((N : ℝ) + 1) ^ Φ.card)) *
        (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) ≤
      ((Ψ_marg' ω₀).card : ℝ) - ((C_marg' ω₀).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hne_univ : (Finset.univ : Finset ((Fin N → ZMod M) × (Fin m → ZMod M))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne_univ fun ω _ => hnone ω
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_omega] at hlt
    have hident :
        ((M : ℝ) ^ N * (M : ℝ) ^ m) *
          (((S.card : ℝ) / (2 * (M : ℝ) ^ m * ((N : ℝ) + 1) ^ Φ.card)) *
            (2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4))) =
        (1 / 2 : ℝ) * (((S.card : ℝ) * (M : ℝ) ^ N) *
          ((2 : ℝ) ^ ((N : ℝ) * (H_base - δ / 4)) / ((N : ℝ) + 1) ^ Φ.card)) := by
      have hMm_ne : (M : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hM_pos)
      have hN_poly_ne : ((N : ℝ) + 1) ^ Φ.card ≠ 0 := by positivity
      field_simp [hMm_ne, hN_poly_ne]
    linarith
  rcases hex_ω with ⟨ω₀, hω₀⟩
  obtain ⟨D, _, hD_match, hD_card⟩ := exists_isInducedMatching_of_coord_filter
    (Nat.succ_pos m) (hypergraphKronPow Φ N)
    (fun j x => x ∈ typeClass N (margType t j) ∧ hashAll α N M ω₀ j x ∈ S_Z)
  have hD_le_Q : (D.card : ℝ) ≤ (hypergraphSubrank (hypergraphKronPow Φ N) : ℝ) := by
    exact_mod_cast card_le_hypergraphSubrank_of_isInducedMatching hD_match
  have hD_ge_diff : ((Ψ_marg' ω₀).card : ℝ) - ((C_marg' ω₀).card : ℝ) ≤ (D.card : ℝ) := by
    have hcast : ((Ψ_marg' ω₀).card : ℝ) ≤ (D.card : ℝ) + ((C_marg' ω₀).card : ℝ) := by
      exact_mod_cast hD_card
    linarith
  exact (hω₀.trans hD_ge_diff).trans hD_le_Q

/-- Core proof of `AVZTheorem3General` for `k = m + 1` with `m ≥ 2` and `B > 0`. -/
private lemma avzTheorem3_succ_ge_two {m : ℕ} (hm : 2 ≤ m)
    {V : Fin (m + 1) → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (hΦ : Φ.Nonempty)
    (α : ∀ j : Fin (m + 1), V j → ℤ) (hα_inj : ∀ j, Function.Injective (α j))
    (hα_sum : ∀ a ∈ Φ, ∑ j : Fin (m + 1), α j (a j) = 0)
    (P : Φ → ℝ) (hP : IsProb P) (B : ℝ)
    (hB_le : B ≤ entBits P id)
    (hRQ : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ Q : R → ℝ, InAVZCoupling Φ P R Q →
        B ≤ entBits P id - (((m + 1 : ℕ) : ℝ) - 2) *
          ((entBits Q id - entBits P id) / (avzDiffRank α R : ℝ))) :
    B ≤ Real.logb 2 (asympHypergraphSubrank Φ) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm_sub1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcast_k : (((m + 1 : ℕ) : ℝ) - 2) = (m : ℝ) - 1 := by push_cast; ring
  have hRQ' : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ Q : R → ℝ, InAVZCoupling Φ P R Q →
        B ≤ entBits P id - ((m : ℝ) - 1) *
          ((entBits Q id - entBits P id) / (avzDiffRank α R : ℝ)) := by
    simpa only [hcast_k] using hRQ
  -- Pick base element `x₀ : Φ` and uniform prime threshold `M₀`
  let x₀ : Φ := ⟨hΦ.choose, hΦ.choose_spec⟩
  obtain ⟨M₀, hM₀⟩ := exists_uniform_prime_threshold Φ α
  let rels : Finset (Finset ((∀ j, V j) × (∀ j, V j))) :=
    (Φ ×ˢ Φ).powerset.filter (InAVZRel Φ)
  -- Show `B - ((m : ℝ) - 1 + 1/2) * δ ≤ log₂ Q̃(Φ)` for every `δ > 0`, then let `δ → 0⁺`
  suffices hdelta : ∀ δ : ℝ, 0 < δ →
      B - ((m : ℝ) - 1 + 1 / 2) * δ ≤ Real.logb 2 (asympHypergraphSubrank Φ) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc_pos : (0 : ℝ) < (m : ℝ) - 1 + 1 / 2 := by linarith
    have hδ_pos : 0 < ε / ((m : ℝ) - 1 + 1 / 2) := div_pos hε hc_pos
    have h := hdelta (ε / ((m : ℝ) - 1 + 1 / 2)) hδ_pos
    have hmul : ((m : ℝ) - 1 + 1 / 2) * (ε / ((m : ℝ) - 1 + 1 / 2)) = ε :=
      mul_div_cancel₀ ε (ne_of_gt hc_pos)
    linarith
  intro δ hδ
  let μ : ℝ := (entBits P id - B) / ((m : ℝ) - 1) + δ
  have hμ_pos : 0 < μ := by
    have h1 : 0 ≤ (entBits P id - B) / ((m : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr hB_le) (le_of_lt hm_sub1_pos)
    linarith
  -- Step 1: Uniform coupling perturbation for all `R ∈ rels`
  have hpert_each : ∀ R : Finset ((∀ j, V j) × (∀ j, V j)),
      ∃ N₁ : ℕ, InAVZRel Φ R → ∀ N ≥ N₁, ∀ Q' : R → ℝ,
        InAVZCoupling Φ (approxProb x₀ P N) R Q' →
          entBits Q' id ≤ entBits P id + (avzDiffRank α R : ℝ) * μ - δ / 2 := by
    intro R
    by_cases hR : InAVZRel Φ R
    · have hr_ge1 : (1 : ℝ) ≤ (avzDiffRank α R : ℝ) := by
        exact_mod_cast avzDiffRank_pos_of_inAVZRel hα_inj hR
      have hr_pos : 0 < (avzDiffRank α R : ℝ) := lt_of_lt_of_le zero_lt_one hr_ge1
      have hU : ∀ Q : R → ℝ, InAVZCoupling Φ P R Q →
          entBits Q id ≤ entBits P id + (avzDiffRank α R : ℝ) * μ - δ := by
        intro Q hQ
        have hstep := hRQ' R hR Q hQ
        have h1 : ((m : ℝ) - 1) * ((entBits Q id - entBits P id) / (avzDiffRank α R : ℝ)) ≤
            entBits P id - B := by linarith
        have h2 : (entBits Q id - entBits P id) / (avzDiffRank α R : ℝ) ≤
            (entBits P id - B) / ((m : ℝ) - 1) := by
          rw [le_div_iff₀ hm_sub1_pos]
          linarith
        have h3 : entBits Q id - entBits P id ≤
            (avzDiffRank α R : ℝ) * ((entBits P id - B) / ((m : ℝ) - 1)) := by
          rwa [div_le_iff₀ hr_pos, mul_comm] at h2
        have h4 : (avzDiffRank α R : ℝ) * ((entBits P id - B) / ((m : ℝ) - 1)) =
            (avzDiffRank α R : ℝ) * μ - (avzDiffRank α R : ℝ) * δ := by
          dsimp only [μ]; ring
        have h5 : δ ≤ (avzDiffRank α R : ℝ) * δ := by nlinarith
        linarith
      obtain ⟨N₁, hN₁⟩ := eventually_coupling_entBits_le_of_approxProb Φ x₀ hP R
        (entBits P id + (avzDiffRank α R : ℝ) * μ - δ) (δ / 2) (by linarith) hU
      refine ⟨N₁, fun _ N hN Q' hQ' => ?_⟩
      have h := hN₁ N hN Q' hQ'
      linarith
    · exact ⟨0, fun h => (hR h).elim⟩
  choose N₁_of hN₁_of using hpert_each
  let N₁ : ℕ := rels.sup N₁_of
  have hpert_all : ∀ N ≥ N₁, ∀ R : Finset ((∀ j, V j) × (∀ j, V j)), InAVZRel Φ R →
      ∀ Q' : R → ℝ, InAVZCoupling Φ (approxProb x₀ P N) R Q' →
        entBits Q' id ≤ entBits P id + (avzDiffRank α R : ℝ) * μ - δ / 2 := by
    intro N hN R hR Q' hQ'
    have hR_mem : R ∈ rels := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hR⟩
      intro xy hxy
      exact Finset.mem_product.mpr (Set.mem_prod.mp (hR.1 hxy))
    exact hN₁_of R hR N (le_trans (Finset.le_sup hR_mem) hN) Q' hQ'
  -- Step 2: Entropy convergence `entBits (approxProb x₀ P N) id ≥ entBits P id - δ / 4`
  have hent_tend : Filter.Tendsto (fun N : ℕ => entBits (approxProb x₀ P N) id)
      Filter.atTop (nhds (entBits P id)) :=
    (continuous_entBits_id.tendsto P).comp (tendsto_approxProb x₀ hP)
  have hev_ent : ∀ᶠ N : ℕ in Filter.atTop, entBits P id - δ / 4 ≤ entBits (approxProb x₀ P N) id :=
    (hent_tend.eventually (lt_mem_nhds (by linarith : entBits P id - δ / 4 < entBits P id))).mono
      fun _ h => le_of_lt h
  -- Step 3: For every `L ≥ 3`, show `B - ((m : ℝ) - 1 + 1/2) * δ - 2 * μ / L ≤ log₂ Q̃(Φ)`
  suffices hL_bound : ∀ L : ℕ, 3 ≤ L →
      B - ((m : ℝ) - 1 + 1 / 2) * δ - 2 * μ / (L : ℝ) ≤ Real.logb 2 (asympHypergraphSubrank Φ) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 * μ / ε + 3)
    have hL3 : 3 ≤ max L₀ 3 := le_max_right _ _
    have hL_pos : (0 : ℝ) < ((max L₀ 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_gt : 2 * μ / ε < ((max L₀ 3 : ℕ) : ℝ) := by
      have hle : (L₀ : ℝ) ≤ ((max L₀ 3 : ℕ) : ℝ) := by exact_mod_cast le_max_left L₀ 3
      linarith
    have hdiv_lt : 2 * μ / ((max L₀ 3 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hL_pos]
      have h := (div_lt_iff₀ hε).mp hL_gt
      linarith
    linarith [hL_bound (max L₀ 3) hL3]
  intro L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  -- Exponent `E := entBits P id - δ / 4 - μ * ((m : ℝ) - 1 + 2 / L)`
  let E : ℝ := entBits P id - δ / 4 - μ * ((m : ℝ) - 1 + 2 / (L : ℝ))
  have hE_eq : E - δ / 4 = B - ((m : ℝ) - 1 + 1 / 2) * δ - 2 * μ / (L : ℝ) := by
    have hμ_sub : entBits P id - ((m : ℝ) - 1) * μ = B - ((m : ℝ) - 1) * δ := by
      dsimp only [μ]
      have hne : (m : ℝ) - 1 ≠ 0 := ne_of_gt hm_sub1_pos
      field_simp [hne]
      ring
    calc E - δ / 4
        = (entBits P id - ((m : ℝ) - 1) * μ) - δ / 2 - 2 * μ / (L : ℝ) := by dsimp only [E]; ring
      _ = (B - ((m : ℝ) - 1) * δ) - δ / 2 - 2 * μ / (L : ℝ) := by rw [hμ_sub]
      _ = B - ((m : ℝ) - 1 + 1 / 2) * δ - 2 * μ / (L : ℝ) := by ring
  -- Constant `A_L` absorbing `(L, m)` factors from `|S| / (2 * M^m)`
  let A_L : ℝ := 2 * (L : ℝ) * (2 * (m : ℝ) ^ (L + 1)) ^ m * (2 : ℝ) ^ ((m - 1) * L + 2)
  have hA_L_pos : 0 < A_L := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  -- Eventual thresholds on `N`:
  -- (a) `M₀ ≤ 2^(μ * N)` so `K = m * (m * d)^L`
  have hev_M₀ : ∀ᶠ N : ℕ in Filter.atTop, (M₀ : ℝ) ≤ (2 : ℝ) ^ (μ * (N : ℝ)) := by
    refine (eventually_const_mul_pow_le_two_rpow (M₀ : ℝ) 0 hμ_pos).mono fun N hN => ?_
    simpa using hN
  -- (b) Collision sum ≤ (1/2) * good sum
  have hev_coll : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card + Φ.card) ≤
        (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) :=
    eventually_const_mul_pow_le_two_rpow (2 * (rels.card : ℝ)) (Φ.card * Φ.card + Φ.card) (by linarith)
  -- (c) Absorb `A_L * (N + 1)^{|Φ|}` into `2^{(δ / 4) * N}`
  have hev_abs : ∀ᶠ N : ℕ in Filter.atTop,
      A_L * ((N : ℝ) + 1) ^ Φ.card ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) :=
    eventually_const_mul_pow_le_two_rpow A_L Φ.card (by linarith)
  -- Combine all eventual conditions
  have hev_all : ∀ᶠ N : ℕ in Filter.atTop,
      max N₁ (m + 1) ≤ N ∧
      entBits P id - δ / 4 ≤ entBits (approxProb x₀ P N) id ∧
      (M₀ : ℝ) ≤ (2 : ℝ) ^ (μ * (N : ℝ)) ∧
      2 * (rels.card : ℝ) * ((N : ℝ) + 1) ^ (Φ.card * Φ.card + Φ.card) ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) ∧
      A_L * ((N : ℝ) + 1) ^ Φ.card ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) :=
    ((Filter.eventually_ge_atTop (max N₁ (m + 1))).and
      (hev_ent.and (hev_M₀.and (hev_coll.and hev_abs))))
  -- For every such `N`, prove `(2 : ℝ)^(E - δ/4) ≤ Q(Φ^{⊠ N})^{1/N}`
  have hev_subrank : ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ (E - δ / 4) ≤ (hypergraphSubrank (hypergraphKronPow Φ N) : ℝ) ^ (N : ℝ)⁻¹ := by
    refine hev_all.mono fun N ⟨hN_ge, hN_ent, hN_M₀, hN_coll, hN_abs⟩ => ?_
    have hN_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN_ge
    have hN_m1 : m + 1 ≤ N := le_trans (le_max_right _ _) hN_ge
    have hN1 : 1 ≤ N := by omega
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    -- Choose Behrend box side `d` and Bertrand prime `M`
    let d : ℕ := Nat.floor ((2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ))) + 1
    have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hd_gt : (2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ)) < (d : ℝ) := by
      dsimp only [d]
      push_cast
      exact Nat.lt_floor_add_one _
    have hd_le : (d : ℝ) ≤ 2 * (2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ)) := by
      dsimp only [d]
      push_cast
      have hfl := Nat.floor_le (le_trans zero_le_one hpow_ge1)
      linarith
    have hdL_gt : (2 : ℝ) ^ (μ * (N : ℝ)) < (d : ℝ) ^ L := by
      have h1 := pow_lt_pow_left₀ hd_gt (by positivity) (by omega : L ≠ 0)
      have h2 : ((2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ))) ^ L = (2 : ℝ) ^ (μ * (N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        field_simp [hL_ne]
      rwa [h2] at h1
    have hM₀_le_mmdL : M₀ ≤ m * (m * d) ^ L := by
      have hreal : (M₀ : ℝ) ≤ ((m * (m * d) ^ L : ℕ) : ℝ) := by
        have hd_le_md : (d : ℝ) ≤ ((m * d : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left d hm1
        have hdL_le : (d : ℝ) ^ L ≤ ((m * (m * d) ^ L : ℕ) : ℝ) := by
          push_cast
          calc (d : ℝ) ^ L
              ≤ ((m : ℝ) * (d : ℝ)) ^ L := pow_le_pow_left₀ (le_of_lt hd_pos) (by exact_mod_cast Nat.le_mul_of_pos_left d hm1) L
            _ ≤ (m : ℝ) * ((m : ℝ) * (d : ℝ)) ^ L := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm1)
        exact hN_M₀.trans ((le_of_lt hdL_gt).trans hdL_le)
      exact_mod_cast hreal
    let K : ℕ := m * (m * d) ^ L
    have hK_ne : K ≠ 0 := by
      have : 1 ≤ K := Nat.mul_le_mul hm1 (Nat.one_le_pow L _ (Nat.mul_le_mul hm1 hd1))
      omega
    obtain ⟨M, hM_prime, hKM, hM2K⟩ := Nat.exists_prime_lt_and_le_two_mul K hK_ne
    have : Fact (Nat.Prime M) := ⟨hM_prime⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_prime.pos
    have hM₀_lt_M : M₀ < M := lt_of_le_of_lt hM₀_le_mmdL hKM
    have hm_lt_M : m < M := by
      have h1 : m ≤ K := Nat.le_mul_of_pos_right m (Nat.pow_pos (Nat.mul_pos (by omega) hd1))
      exact lt_of_le_of_lt h1 hKM
    have hm_ne_M : (m : ZMod M) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact not_le_of_gt hm_lt_M (Nat.le_of_dvd (by omega) hdvd)
    have h2μN_lt_M : (2 : ℝ) ^ (μ * (N : ℝ)) < (M : ℝ) := by
      have h1 : (d : ℝ) ^ L ≤ (K : ℝ) := by
        dsimp only [K]
        push_cast
        calc (d : ℝ) ^ L
            ≤ ((m : ℝ) * (d : ℝ)) ^ L :=
              pow_le_pow_left₀ (le_of_lt hd_pos) (by exact_mod_cast Nat.le_mul_of_pos_left d hm1) L
          _ ≤ (m : ℝ) * ((m : ℝ) * (d : ℝ)) ^ L :=
              le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm1)
      have h2 : (K : ℝ) < (M : ℝ) := by exact_mod_cast hKM
      exact hdL_gt.trans_le (h1.trans (le_of_lt h2))
    -- Construct fixed-`L` Behrend `m`-average-free set `S`
    obtain ⟨S, hS_lt, hS_card, hS_free⟩ := exists_avgFree_finset (m := m) (L := L) (d := d) hm1
    have hS_bound : ∀ b ∈ S, m * b < M := fun b hb =>
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hS_lt b hb) hm1) (le_of_lt hKM)
    -- Apply fixed-`(N, M, S, t)` hash-averaging & connected-component pruning lower bound
    have hhash_lb := hash_averaging_lower_bound hm1 Φ α hα_sum N M hN1 hN_m1 hm_ne_M S hS_bound
      hS_free (approxType x₀ P N) (sum_approxType_eq x₀ hP N) (entBits P id) μ δ hN_ent h2μN_lt_M
      (fun R hR => hM₀ R hR M hM₀_lt_M) (hpert_all N hN_N₁) hN_coll
    -- Lower-bound `|S| / (2 * M^m)` in terms of `A_L` and `2^{μ * N * (m - 1 + 2 / L)}`
    have hM_ub : (M : ℝ) ≤ (2 * (m : ℝ) ^ (L + 1)) * (d : ℝ) ^ L := by
      have h1 : (M : ℝ) ≤ (2 * K : ℝ) := by exact_mod_cast hM2K
      dsimp only [K] at h1
      push_cast at h1
      calc (M : ℝ) ≤ 2 * ((m : ℝ) * ((m : ℝ) * (d : ℝ)) ^ L) := h1
        _ = (2 * (m : ℝ) ^ (L + 1)) * (d : ℝ) ^ L := by rw [mul_pow, pow_succ]; ring
    have hMm_ub : (M : ℝ) ^ m ≤ (2 * (m : ℝ) ^ (L + 1)) ^ m * (d : ℝ) ^ (m * L) := by
      calc (M : ℝ) ^ m
          ≤ ((2 * (m : ℝ) ^ (L + 1)) * (d : ℝ) ^ L) ^ m := pow_le_pow_left₀ (le_of_lt hM_pos) hM_ub m
        _ = (2 * (m : ℝ) ^ (L + 1)) ^ m * ((d : ℝ) ^ L) ^ m := mul_pow _ _ m
        _ = (2 * (m : ℝ) ^ (L + 1)) ^ m * (d : ℝ) ^ (m * L) := by rw [← pow_mul, mul_comm L m]
    have hd_exp_ub :
        (d : ℝ) ^ ((m - 1) * L + 2) ≤
          (2 : ℝ) ^ ((m - 1) * L + 2) * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))) := by
      calc (d : ℝ) ^ ((m - 1) * L + 2)
          ≤ (2 * (2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ))) ^ ((m - 1) * L + 2) :=
            pow_le_pow_left₀ (le_of_lt hd_pos) hd_le _
        _ = (2 : ℝ) ^ ((m - 1) * L + 2) *
            ((2 : ℝ) ^ (μ * (N : ℝ) / (L : ℝ))) ^ ((m - 1) * L + 2) := mul_pow _ _ _
        _ = (2 : ℝ) ^ ((m - 1) * L + 2) *
            (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1
            have hcast_m1 : (((m - 1) * L + 2 : ℕ) : ℝ) = ((m : ℝ) - 1) * (L : ℝ) + 2 := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm1]
              push_cast; ring
            rw [hcast_m1]
            field_simp [hL_ne]
    have hS_over_Mm :
        (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))))⁻¹ ≤
          (S.card : ℝ) / (2 * (M : ℝ) ^ m) := by
      have hdenom_pos : 0 < A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))) := by positivity
      have h2Mm_pos : 0 < 2 * (M : ℝ) ^ m := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hdenom_pos h2Mm_pos, one_mul]
      have hprod_d : (d : ℝ) ^ L * (d : ℝ) ^ ((m - 1) * L + 2) = (d : ℝ) ^ 2 * (d : ℝ) ^ (m * L) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have : L + (m - 1) * L = m * L := by
          calc L + (m - 1) * L = 1 * L + (m - 1) * L := by ring
            _ = (1 + (m - 1)) * L := by rw [← add_mul]
            _ = m * L := by rw [Nat.add_sub_of_le hm1]
        omega
      have hL_d2_pos : 0 < (L : ℝ) * (d : ℝ) ^ 2 := by positivity
      have hS_mul : (d : ℝ) ^ L ≤ (S.card : ℝ) * ((L : ℝ) * (d : ℝ) ^ 2) := by
        rwa [div_le_iff₀ hL_d2_pos] at hS_card
      have hstep :
          2 * (M : ℝ) ^ m * ((L : ℝ) * (d : ℝ) ^ 2) ≤
            (d : ℝ) ^ L * (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := by
        calc 2 * (M : ℝ) ^ m * ((L : ℝ) * (d : ℝ) ^ 2)
            ≤ 2 * ((2 * (m : ℝ) ^ (L + 1)) ^ m * (d : ℝ) ^ (m * L)) * ((L : ℝ) * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMm_ub (by norm_num)) (by positivity)
          _ = (2 * (L : ℝ) * (2 * (m : ℝ) ^ (L + 1)) ^ m) * ((d : ℝ) ^ 2 * (d : ℝ) ^ (m * L)) := by ring
          _ = (2 * (L : ℝ) * (2 * (m : ℝ) ^ (L + 1)) ^ m) *
              ((d : ℝ) ^ L * (d : ℝ) ^ ((m - 1) * L + 2)) := by rw [← hprod_d]
          _ ≤ (2 * (L : ℝ) * (2 * (m : ℝ) ^ (L + 1)) ^ m) *
              ((d : ℝ) ^ L * ((2 : ℝ) ^ ((m - 1) * L + 2) *
                (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_exp_ub (by positivity)) (by positivity)
          _ = (d : ℝ) ^ L * (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := by
              dsimp only [A_L]; ring
      have hmul_S := mul_le_mul_of_nonneg_right hS_mul
        (le_of_lt hdenom_pos)
      have hcomb : 2 * (M : ℝ) ^ m * ((L : ℝ) * (d : ℝ) ^ 2) ≤
          (S.card : ℝ) * (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) *
            ((L : ℝ) * (d : ℝ) ^ 2) := by
        calc 2 * (M : ℝ) ^ m * ((L : ℝ) * (d : ℝ) ^ 2)
            ≤ (d : ℝ) ^ L * (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := hstep
          _ ≤ (S.card : ℝ) * ((L : ℝ) * (d : ℝ) ^ 2) *
              (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := hmul_S
          _ = (S.card : ℝ) * (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) *
              ((L : ℝ) * (d : ℝ) ^ 2) := by ring
      exact le_of_mul_le_mul_right hcomb hL_d2_pos
    -- Combine into `(2 : ℝ)^(N * (E - δ/4)) ≤ hypergraphSubrank (hypergraphKronPow Φ N)`
    have hQ_lb : (2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) ≤ (hypergraphSubrank (hypergraphKronPow Φ N) : ℝ) := by
      have hN_poly_pos : 0 < ((N : ℝ) + 1) ^ Φ.card := by positivity
      have h1 : (2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) ≤
          ((S.card : ℝ) / (2 * (M : ℝ) ^ m * ((N : ℝ) + 1) ^ Φ.card)) *
            (2 : ℝ) ^ ((N : ℝ) * (entBits P id - δ / 4)) := by
        have hrew : (S.card : ℝ) / (2 * (M : ℝ) ^ m * ((N : ℝ) + 1) ^ Φ.card) =
            ((S.card : ℝ) / (2 * (M : ℝ) ^ m)) / ((N : ℝ) + 1) ^ Φ.card := by
          rw [div_div]
        rw [hrew]
        have hstep1 :
            (A_L * ((N : ℝ) + 1) ^ Φ.card * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))))⁻¹ ≤
              ((S.card : ℝ) / (2 * (M : ℝ) ^ m)) / ((N : ℝ) + 1) ^ Φ.card := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hN_poly_pos, one_mul]
          have h := mul_le_mul_of_nonneg_right hS_over_Mm (le_of_lt hN_poly_pos)
          have hmul2 := mul_le_mul_of_nonneg_right h (show 0 ≤ A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))) by positivity)
          have hne_a : A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))) ≠ 0 := by positivity
          rw [mul_right_comm, inv_mul_cancel₀ hne_a, one_mul] at hmul2
          calc ((N : ℝ) + 1) ^ Φ.card
              ≤ (S.card : ℝ) / (2 * (M : ℝ) ^ m) * ((N : ℝ) + 1) ^ Φ.card *
                  (A_L * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := hmul2
            _ = (S.card : ℝ) / (2 * (M : ℝ) ^ m) *
                  (A_L * ((N : ℝ) + 1) ^ Φ.card * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := by ring
        have hstep2 :
            (2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) ≤
              (A_L * ((N : ℝ) + 1) ^ Φ.card * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))))⁻¹ *
                (2 : ℝ) ^ ((N : ℝ) * (entBits P id - δ / 4)) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) *
                (A_L * ((N : ℝ) + 1) ^ Φ.card * (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ))))
              = (A_L * ((N : ℝ) + 1) ^ Φ.card) *
                ((2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) *
                  (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) := by ring
            _ ≤ (2 : ℝ) ^ ((δ / 4) * (N : ℝ)) *
                ((2 : ℝ) ^ ((N : ℝ) * (E - δ / 4)) *
                  (2 : ℝ) ^ (μ * (N : ℝ) * ((m : ℝ) - 1 + 2 / (L : ℝ)))) :=
                mul_le_mul_of_nonneg_right hN_abs (by positivity)
            _ = (2 : ℝ) ^ ((N : ℝ) * (entBits P id - δ / 4)) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1
                dsimp only [E]
                ring
        exact hstep2.trans (mul_le_mul_of_nonneg_right hstep1 (by positivity))
      exact h1.trans hhash_lb
    -- Raise to `(N : ℝ)⁻¹`
    have hrpow := Real.rpow_le_rpow (by positivity) hQ_lb (inv_nonneg.mpr (le_of_lt hN_pos))
    rw [← Real.rpow_mul (by norm_num), mul_comm (N : ℝ), mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hN_pos), mul_one] at hrpow
    exact hrpow
  -- Take `N → ∞` using Fekete's limit `hypergraphSubrank_tendsto_asympHypergraphSubrank`
  have h2pow_le : (2 : ℝ) ^ (E - δ / 4) ≤ asympHypergraphSubrank Φ :=
    ge_of_tendsto (hypergraphSubrank_tendsto_asympHypergraphSubrank Φ hΦ) hev_subrank
  -- Apply `Real.logb 2`
  have hasymp_pos : 0 < asympHypergraphSubrank Φ :=
    lt_of_lt_of_le zero_lt_one (one_le_asympHypergraphSubrank hΦ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 : ℝ) ^ (E - δ / 4)) ≤ Real.log (asympHypergraphSubrank Φ) :=
    Real.log_le_log (by positivity) h2pow_le
  rw [Real.log_rpow (by norm_num)] at hlog_le
  have hlogb_le : E - δ / 4 ≤ Real.logb 2 (asympHypergraphSubrank Φ) := by
    unfold Real.logb
    exact (le_div_iff₀ hlog2_pos).mpr hlog_le
  rwa [hE_eq] at hlogb_le

/-- **Unconditional AVZ Theorem 3 (`AVZTheorem3General`)**: for every `k ≥ 2`, tight nonempty
    `k`-partite hypergraph `Φ`, probability law `P` on `Φ`, and threshold `B` satisfying the
    entropy and coupling bounds, `B ≤ log₂ Q̃(Φ)`. Proved with zero `sorry`, zero `native_decide`,
    and standard axioms. -/
theorem avzTheorem3General : AVZTheorem3General := by
  intro k hk V _ _ Φ hΦ α hα_inj hα_sum P hP B hB hRQ
  by_cases hB0 : B ≤ 0
  · have h1 : (1 : ℝ) ≤ asympHypergraphSubrank Φ := one_le_asympHypergraphSubrank hΦ
    have hlog0 : (0 : ℝ) ≤ Real.logb 2 (asympHypergraphSubrank Φ) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg h1) (le_of_lt (Real.log_pos (by norm_num)))
    exact hB0.trans hlog0
  · by_cases hk2 : k = 2
    · subst hk2
      exact avzTheorem3_two Φ hΦ α hα_inj hα_sum P hP B hB
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      exact avzTheorem3_succ_ge_two hm2 Φ hΦ α hα_inj hα_sum P hP B hB hRQ

end LimitAssembly

end FourAP
