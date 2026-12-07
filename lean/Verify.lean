import FourAP

set_option autoImplicit false

open scoped BigOperators Topology

/-!
# Verification Harness for `C01`, `C02`, and `C04b`

Checks exact public theorem types by type ascription and prints all kernel axioms used.
-/

-- C01 (Necessity over any finite-dimensional F-space V)
example {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {k : ℕ} (hk : 3 ≤ k) (α : Fin k → F) (hα : Function.Injective α)
    (W : Submodule F (V × V)) (m : Fin k) :
    Module.finrank F W + (k - 3) * Module.finrank F (W.map (FourAP.projMap (α m))) ≤
      ∑ j ∈ Finset.univ.erase m, Module.finrank F (W.map (FourAP.projMap (α j))) :=
  FourAP.linear_rank_surcharge_nec hk α hα W m

-- C01 (Full Necessity + Sufficiency characterization in (F^n)^2)
example {F : Type*} [Field F] {k n : ℕ} (hk : 3 ≤ k) (α : Fin k → F) (hα : Function.Injective α)
    (h : ℕ) (r : Fin k → ℕ) :
    (∃ W : Submodule F ((Fin n → F) × (Fin n → F)),
      Module.finrank F W = h ∧
      ∀ j : Fin k, Module.finrank F (W.map (FourAP.projMap (V := Fin n → F) (α j))) = r j) ↔
    ((∀ j : Fin k, r j ≤ min h n) ∧
     (∀ m : Fin k, h + (k - 3) * r m ≤ ∑ j ∈ Finset.univ.erase m, r j)) :=
  FourAP.linear_rank_surcharge_iff hk α hα h r

-- C01 (Sharp projective k = q + 1, h = n = 1 failure)
example {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (F × F)) (hW : Module.finrank F W = 1) :
    ∃ s : Option F,
      Module.finrank F
        (W.map (FourAP.projForm (V := F)
          (match s with | some α => ((1 : F), α) | none => ((0 : F), (1 : F))))) = 0 :=
  FourAP.projective_all_ones_impossible_at_card_add_one W hW

-- C02 (Tao-Vu Prop. 3.6 / Lau-Nair Theorem 5 & Corollary 3 on any abelian group G)
example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {p : Ω → ℝ} (hp : FourAP.IsProb p) (U V : Ω → G) :
    5 * FourAP.ent p (fun ω => (U ω, V ω)) + FourAP.ent p (fun ω => U ω - V ω) ≤
      4 * FourAP.ent p U + 4 * FourAP.ent p V + 3 * FourAP.ent p (fun ω => U ω + V ω) :=
  FourAP.tao_vu_sum_diff_ent_le hp U V

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {p : Ω → ℝ} (hp : FourAP.IsProb p) (U V : Ω → G) :
    6 * FourAP.ent p (fun ω => U ω - V ω) ≤
      4 * FourAP.ent p U + 4 * FourAP.ent p V + 3 * FourAP.ent p (fun ω => U ω + V ω) :=
  FourAP.sum_diff_six_ent_le hp U V

-- C02 Part 1 (Harmonic primes p = 5 and p = 7: <= 11/6 upper bound on F_p^n for all n)
example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {p : Ω → ℝ} (hp : FourAP.IsProb p) (X D : Ω → (Fin n → ZMod 5)) :
    6 * FourAP.ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (FourAP.ent p X) (max (FourAP.ent p (fun ω => X ω + D ω))
        (FourAP.ent p (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_upper_five n hp X D

example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {p : Ω → ℝ} (hp : FourAP.IsProb p) (X D : Ω → (Fin n → ZMod 7)) :
    6 * FourAP.ent p (fun ω => X ω + 3 • D ω) ≤
      11 * max (FourAP.ent p X) (max (FourAP.ent p (fun ω => X ω + D ω))
        (FourAP.ent p (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_upper_seven n hp X D

-- C02 Part 2 (Non-harmonic primes p >= 11: strict > 11/6 equal-marginal witness on F_p^n for n >= 1)
example {p n : ℕ} (hp : 11 ≤ p) (hn : 1 ≤ n) :
    ∃ (w : Fin 7 → ℝ) (X D : Fin 7 → (Fin n → ZMod p)),
      FourAP.IsProb w ∧
      FourAP.ent w (fun i => X i + D i) = FourAP.ent w X ∧
      FourAP.ent w (fun i => X i + 2 • D i) = FourAP.ent w X ∧
      0 < FourAP.ent w X ∧
      11 * FourAP.ent w X < 6 * FourAP.ent w (fun i => X i + 3 • D i) :=
  FourAP.four_ap_lower_ge_eleven hp hn

-- C04b Part 1 (All primes p >= 5, all n: uniform 51/26 < 2 upper bounds on F_p^n)
example {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → (Fin n → ZMod p)) :
    26 * FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      16 * FourAP.ent w X + 20 * FourAP.ent w Y + 15 * FourAP.ent w (fun ω => X ω + Y ω) :=
  FourAP.slope_minus_three_prime_ge_five hp_prime hp5 n hw X Y

example {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    26 * FourAP.ent w (fun ω => X ω + 3 • D ω) ≤
      51 * max (FourAP.ent w X) (max (FourAP.ent w (fun ω => X ω + D ω))
        (FourAP.ent w (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_max_upper_prime_ge_five hp_prime hp5 n hw X D

-- C04b Part 2 (Characteristic 11, all n: sharpened 41/21 < 2 upper bounds on F_11^n)
example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → (Fin n → ZMod 11)) :
    21 * FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      13 * FourAP.ent w X + 12 * FourAP.ent w Y + 16 * FourAP.ent w (fun ω => X ω + Y ω) :=
  FourAP.slope_minus_three_eleven n hw X Y

example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → (Fin n → ZMod 11)) :
    21 * FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      41 * max (FourAP.ent w X) (max (FourAP.ent w Y) (FourAP.ent w (fun ω => X ω + Y ω))) :=
  FourAP.slope_minus_three_max_eleven n hw X Y

example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X D : Ω → (Fin n → ZMod 11)) :
    21 * FourAP.ent w (fun ω => X ω + 3 • D ω) ≤
      41 * max (FourAP.ent w X) (max (FourAP.ent w (fun ω => X ω + D ω))
        (FourAP.ent w (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_max_upper_eleven n hw X D

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (A B : Ω → G) :
    20 * FourAP.ent w (fun ω => (A ω, B ω)) + FourAP.ent w (fun ω => A ω + 3 • B ω) ≤
      14 * FourAP.ent w A + 14 * FourAP.ent w B + 13 * FourAP.ent w (fun ω => A ω + B ω) :=
  FourAP.add_three_nsmul_weighted_ent_le hw A B

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (A B : Ω → G) :
    21 * FourAP.ent w (fun ω => A ω + 3 • B ω) ≤
      14 * FourAP.ent w A + 14 * FourAP.ent w B + 13 * FourAP.ent w (fun ω => A ω + B ω) :=
  FourAP.add_three_nsmul_ent_le hw A B

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → G) :
    23 * FourAP.ent w (fun ω => (X ω, Y ω)) + FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      15 * FourAP.ent w X + 16 * FourAP.ent w Y + 16 * FourAP.ent w (fun ω => X ω + Y ω) :=
  FourAP.slope_minus_three_weighted_forty_seven_of_two_nsmul_inj h2 hw X Y

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    (h2 : Function.Injective (fun g : G => (2 : ℕ) • g))
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → G) :
    24 * FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      15 * FourAP.ent w X + 16 * FourAP.ent w Y + 16 * FourAP.ent w (fun ω => X ω + Y ω) :=
  FourAP.slope_minus_three_forty_seven_of_two_nsmul_inj h2 hw X Y

example {Ω : Type*} [Fintype Ω] {p : ℕ}
    (hp_prime : Nat.Prime p) (hp5 : 5 ≤ p) (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X D : Ω → (Fin n → ZMod p)) :
    24 * FourAP.ent w (fun ω => X ω + 3 • D ω) ≤
      47 * max (FourAP.ent w X) (max (FourAP.ent w (fun ω => X ω + D ω))
        (FourAP.ent w (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_max_upper_forty_seven_prime_ge_five hp_prime hp5 n hw X D

-- C04b Part 3 (Unconditional selector-free 25/13 bound on A + 3 • B over every abelian group & F_11^n)
example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (A B : Ω → G) :
    12 * FourAP.ent w (fun ω => (A ω, B ω)) + FourAP.ent w (fun ω => A ω + 3 • B ω) ≤
      9 * FourAP.ent w A + 7 * FourAP.ent w B + 9 * FourAP.ent w (fun ω => A ω + B ω) :=
  FourAP.add_three_nsmul_weighted_twenty_five_ent_le hw A B

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (A B : Ω → G) :
    13 * FourAP.ent w (fun ω => A ω + 3 • B ω) ≤
      9 * FourAP.ent w A + 7 * FourAP.ent w B + 9 * FourAP.ent w (fun ω => A ω + B ω) :=
  FourAP.add_three_nsmul_twenty_five_thirteen_ent_le hw A B

example {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (A B : Ω → G) :
    13 * FourAP.ent w (fun ω => A ω + 3 • B ω) ≤
      25 * max (FourAP.ent w A) (max (FourAP.ent w B) (FourAP.ent w (fun ω => A ω + B ω))) :=
  FourAP.add_three_nsmul_max_twenty_five_thirteen_ent_le hw A B

example {Ω M : Type*} [Fintype Ω] [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → M) :
    12 * FourAP.ent w (fun ω => (X ω, Y ω)) + FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      9 * FourAP.ent w X + 9 * FourAP.ent w Y + 7 * FourAP.ent w (fun ω => X ω + Y ω) :=
  FourAP.slope_minus_three_weighted_twenty_five_mod_eleven hw X Y

example {Ω M : Type*} [Fintype Ω] [AddCommGroup M] [Module (ZMod 11) M] [DecidableEq M]
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X Y : Ω → M) :
    13 * FourAP.ent w (fun ω => X ω - 3 • Y ω) ≤
      25 * max (FourAP.ent w X) (max (FourAP.ent w Y) (FourAP.ent w (fun ω => X ω + Y ω))) :=
  FourAP.slope_minus_three_max_twenty_five_mod_eleven hw X Y

example {Ω : Type*} [Fintype Ω] (n : ℕ)
    {w : Ω → ℝ} (hw : FourAP.IsProb w) (X D : Ω → (Fin n → ZMod 11)) :
    13 * FourAP.ent w (fun ω => X ω + 3 • D ω) ≤
      25 * max (FourAP.ent w X) (max (FourAP.ent w (fun ω => X ω + D ω))
        (FourAP.ent w (fun ω => X ω + 2 • D ω))) :=
  FourAP.four_ap_max_upper_twenty_five_eleven n hw X D

-- p = 5 4-AP Asymptotic Subrank (Targets 2(a), 2(b), 2(c), A1, A2)
example : FourAP.sliceEightFive.card = 85 := FourAP.card_sliceEightFive
example : FourAP.phiFive.card = 79 := FourAP.card_phiFive

example (i : Fin 4 → Fin 5) :
    i ∈ FourAP.phiFive ↔ (∑ j : Fin 4, (i j).1) = 8 ∧ FourAP.momentFive i ≠ 0 :=
  FourAP.phiFive_eq_nonzero_moment_deg_eight i

example (i : Fin 4 → Fin 5) (hdeg : (∑ j : Fin 4, (i j).1) < 8) :
    FourAP.momentFive i = 0 :=
  FourAP.momentFive_eq_zero_of_sum_lt_eight i hdeg

example {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) :
    ((FourAP.phiFive ×ˢ FourAP.phiFive).filter
      (fun xy => xy.1 j₁ = xy.2 j₁ ∧ xy.1 j₂ = xy.2 j₂)).card ≤ 281 :=
  FourAP.pair_collision_card_le_281 hne

example :
    FourAP.IsProb (fun x : FourAP.phiFive => (FourAP.pWitFiveRat x : ℝ)) ∧
    (∀ j : Fin 4, ∀ v : Fin 5,
      FourAP.massOf (fun x : FourAP.phiFive => (FourAP.pWitFiveRat x : ℝ))
        (fun x => x.1 j) v = 1 / 5) ∧
    (∑ x : FourAP.phiFive, (FourAP.pWitFiveRat x) ^ 2 = (199 : ℚ) / 15600) ∧
    (5 : ℚ) * 9 * (199 / 15600) < 1 ∧
    (5 : ℚ) * 281 ^ 2 * ((199 : ℚ) / 15600) ^ 3 < 1 :=
  FourAP.pWitFive_uniform_and_collision

example :
    ∃ P : FourAP.phiFive → ℝ,
      FourAP.IsProb P ∧
      Real.logb 2 5 ≤ FourAP.entBits P id ∧
      (∃ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)),
        FourAP.InAVZRel FourAP.phiFive R ∧
        ∃ Q : R → ℝ, FourAP.InAVZCoupling FourAP.phiFive P R Q) ∧
      (∀ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)),
        FourAP.InAVZRel FourAP.phiFive R →
        ∀ Q : R → ℝ, FourAP.InAVZCoupling FourAP.phiFive P R Q →
          Real.logb 2 5 ≤
            FourAP.entBits P id -
              2 * ((FourAP.entBits Q id - FourAP.entBits P id) /
                (FourAP.avzDiffRank FourAP.alphaFive R : ℝ))) :=
  FourAP.exists_optimal_law_discharging_avz_five

example :
    ∀ {k : ℕ} (_hk : 2 ≤ k) {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
      (Φ : Finset (∀ j, V j)) (_hΦ : Φ.Nonempty)
      (α : ∀ j : Fin k, V j → ℤ) (_hα_inj : ∀ j, Function.Injective (α j))
      (_hα_sum : ∀ a ∈ Φ, ∑ j : Fin k, α j (a j) = 0)
      (P : Φ → ℝ) (_hP : FourAP.IsProb P) (B : ℝ),
      B ≤ FourAP.entBits P id →
      (∀ R : Finset ((∀ j, V j) × (∀ j, V j)), FourAP.InAVZRel Φ R →
        ∀ Q : R → ℝ, FourAP.InAVZCoupling Φ P R Q →
          B ≤ FourAP.entBits P id -
            ((k : ℝ) - 2) *
              ((FourAP.entBits Q id - FourAP.entBits P id) / (FourAP.avzDiffRank α R : ℝ))) →
      B ≤ Real.logb 2 (FourAP.asympHypergraphSubrank Φ) :=
  FourAP.avzTheorem3General

example : FourAP.AVZTheorem3General → FourAP.AVZTheorem3PhiFive :=
  FourAP.avzTheorem3General_implies_phiFive

example :
    ∀ (P : FourAP.phiFive → ℝ), FourAP.IsProb P → ∀ (B : ℝ),
      B ≤ FourAP.entBits P id →
      (∀ R : Finset ((Fin 4 → Fin 5) × (Fin 4 → Fin 5)), FourAP.InAVZRel FourAP.phiFive R →
        ∀ Q : R → ℝ, FourAP.InAVZCoupling FourAP.phiFive P R Q →
          B ≤ FourAP.entBits P id -
            2 * ((FourAP.entBits Q id - FourAP.entBits P id) /
              (FourAP.avzDiffRank FourAP.alphaFive R : ℝ))) →
      B ≤ Real.logb 2 (FourAP.asympHypergraphSubrank FourAP.phiFive) :=
  FourAP.avzTheorem3PhiFive

example {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) :
    BddAbove {s : ℕ | ∃ Ψ : Finset (∀ j, V j), FourAP.IsInducedMatching Φ Ψ ∧ Ψ.card = s} :=
  FourAP.hypergraphSubrank_bddAbove Φ

example {k : ℕ} {V : Fin k → Type} [∀ j, DecidableEq (V j)] (Φ : Finset (∀ j, V j)) :
    ∃ Ψ : Finset (∀ j, V j),
      FourAP.IsInducedMatching Φ Ψ ∧ Ψ.card = FourAP.hypergraphSubrank Φ :=
  FourAP.exists_isInducedMatching_card_eq_hypergraphSubrank Φ

example {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) :
    BddAbove ((fun m : ℕ =>
      (FourAP.hypergraphSubrank (FourAP.hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹) '' Set.Ici 1) :=
  FourAP.asympHypergraphSubrank_bddAbove Φ

example {k : ℕ} {V : Fin k → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (Φ : Finset (∀ j, V j)) (hΦ : Φ.Nonempty) :
    Filter.Tendsto
      (fun m : ℕ => (FourAP.hypergraphSubrank (FourAP.hypergraphKronPow Φ m) : ℝ) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds (FourAP.asympHypergraphSubrank Φ)) :=
  FourAP.hypergraphSubrank_tendsto_asympHypergraphSubrank Φ hΦ

example (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    BddAbove {s : ℕ | FourAP.TensorRestrictsTo K T (FourAP.unitFourTensor K s)} :=
  FourAP.tensorSubrank_bddAbove K T

example (K : Type*) [Field K]
    {I : Fin 4 → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (T : (∀ j, I j) → K) :
    FourAP.TensorRestrictsTo K T (FourAP.unitFourTensor K (FourAP.tensorSubrank K T)) :=
  FourAP.exists_tensorRestrictsTo_eq_tensorSubrank K T

example (K : Type*) [Field K] [CharP K 5] :
    Filter.Tendsto
      (fun m : ℕ =>
        (FourAP.tensorSubrank K (FourAP.tensorKronPow K (FourAP.fourAPTensorFive K) m) : ℝ) ^
          (m : ℝ)⁻¹)
      Filter.atTop (nhds (5 : ℝ)) ∧
    sSup ((fun m : ℕ =>
      (FourAP.tensorSubrank K (FourAP.tensorKronPow K (FourAP.fourAPTensorFive K) m) : ℝ) ^
        (m : ℝ)⁻¹) '' Set.Ici 1) = 5 :=
  FourAP.four_ap_asymp_subrank_five K

/-- info: 'FourAP.linear_rank_surcharge_nec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.linear_rank_surcharge_nec

/-- info: 'FourAP.linear_rank_surcharge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.linear_rank_surcharge_iff

/-- info: 'FourAP.projective_all_ones_impossible_at_card_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.projective_all_ones_impossible_at_card_add_one

/-- info: 'FourAP.tao_vu_sum_diff_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.tao_vu_sum_diff_ent_le

/-- info: 'FourAP.sum_diff_six_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.sum_diff_six_ent_le

/-- info: 'FourAP.four_ap_upper_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_upper_five

/-- info: 'FourAP.four_ap_upper_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_upper_seven

/-- info: 'FourAP.four_ap_lower_ge_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_lower_ge_eleven

/-- info: 'FourAP.slope_minus_three_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_prime_ge_five

/-- info: 'FourAP.four_ap_upper_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_upper_prime_ge_five

/-- info: 'FourAP.four_ap_max_upper_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_max_upper_prime_ge_five

/-- info: 'FourAP.slope_minus_three_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_eleven

/-- info: 'FourAP.slope_minus_three_max_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_max_eleven

/-- info: 'FourAP.four_ap_upper_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_upper_eleven

/-- info: 'FourAP.four_ap_max_upper_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_max_upper_eleven

/-- info: 'FourAP.add_three_nsmul_weighted_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.add_three_nsmul_weighted_ent_le

/-- info: 'FourAP.add_three_nsmul_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.add_three_nsmul_ent_le

/--
info: 'FourAP.slope_minus_three_weighted_forty_seven_of_two_nsmul_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms FourAP.slope_minus_three_weighted_forty_seven_of_two_nsmul_inj

/-- info: 'FourAP.slope_minus_three_forty_seven_of_two_nsmul_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_forty_seven_of_two_nsmul_inj

/-- info: 'FourAP.slope_minus_three_forty_seven_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_forty_seven_prime_ge_five

/-- info: 'FourAP.four_ap_upper_forty_seven_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_upper_forty_seven_prime_ge_five

/-- info: 'FourAP.four_ap_max_upper_forty_seven_prime_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_max_upper_forty_seven_prime_ge_five

/-- info: 'FourAP.add_three_nsmul_weighted_twenty_five_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.add_three_nsmul_weighted_twenty_five_ent_le

/-- info: 'FourAP.add_three_nsmul_twenty_five_thirteen_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.add_three_nsmul_twenty_five_thirteen_ent_le

/-- info: 'FourAP.add_three_nsmul_max_twenty_five_thirteen_ent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.add_three_nsmul_max_twenty_five_thirteen_ent_le

/-- info: 'FourAP.slope_minus_three_weighted_twenty_five_mod_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_weighted_twenty_five_mod_eleven

/-- info: 'FourAP.slope_minus_three_max_twenty_five_mod_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.slope_minus_three_max_twenty_five_mod_eleven

/-- info: 'FourAP.four_ap_max_upper_twenty_five_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_max_upper_twenty_five_eleven

/-- info: 'FourAP.card_sliceEightFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.card_sliceEightFive

/-- info: 'FourAP.card_phiFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.card_phiFive

/-- info: 'FourAP.phiFive_eq_nonzero_moment_deg_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.phiFive_eq_nonzero_moment_deg_eight

/-- info: 'FourAP.momentFive_eq_zero_of_sum_lt_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.momentFive_eq_zero_of_sum_lt_eight

/-- info: 'FourAP.pair_collision_card_le_281' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.pair_collision_card_le_281

/-- info: 'FourAP.pWitFive_uniform_and_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.pWitFive_uniform_and_collision

/-- info: 'FourAP.exists_optimal_law_discharging_avz_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.exists_optimal_law_discharging_avz_five

/-- info: 'FourAP.avzTheorem3General' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.avzTheorem3General

/-- info: 'FourAP.avzTheorem3General_implies_phiFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.avzTheorem3General_implies_phiFive

/-- info: 'FourAP.avzTheorem3PhiFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.avzTheorem3PhiFive

/-- info: 'FourAP.hypergraphSubrank_bddAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.hypergraphSubrank_bddAbove

/-- info: 'FourAP.exists_isInducedMatching_card_eq_hypergraphSubrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.exists_isInducedMatching_card_eq_hypergraphSubrank

/-- info: 'FourAP.asympHypergraphSubrank_bddAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.asympHypergraphSubrank_bddAbove

/-- info: 'FourAP.hypergraphSubrank_tendsto_asympHypergraphSubrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.hypergraphSubrank_tendsto_asympHypergraphSubrank

/-- info: 'FourAP.tensorSubrank_bddAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.tensorSubrank_bddAbove

/-- info: 'FourAP.exists_tensorRestrictsTo_eq_tensorSubrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.exists_tensorRestrictsTo_eq_tensorSubrank

/-- info: 'FourAP.four_ap_asymp_subrank_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourAP.four_ap_asymp_subrank_five
