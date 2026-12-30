/-
Copyright (c) 2026 Daniel Lyng, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed
public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.Simplex

/-!
# Finite independent mixed strategies

On finite action spaces, each player's mixed action is a finite probability distribution, or
equivalently a point of the standard simplex. Independent action laws give finite expected payoffs
in a real module. With complete normed real vector payoffs and discrete measurable actions, these
expectations agree with integration against independent probability measures.

## Main definitions

* `StrategicGame.FiniteMixedStrategy` gives profiles of finite action distributions.
* `StrategicGame.finiteExpectedPayoff` averages payoffs under the independent product law.
* `StrategicGame.finiteMixedExtension` is the strategic game on finite distributions.
* `StrategicGame.IsFiniteMixedNash` is Nash equilibrium in the finite mixed extension.

## Main statements

* `StrategicGame.finiteExpectedPayoff_eq_sum` gives the finite independent expected-payoff formula.
* `StrategicGame.isFiniteMixedNash_iff_isMixedNash` identifies finite and measure equilibria.
* `StrategicGame.isFiniteMixedNash_iff_ofOutcome_mixed_isNash` identifies finite equilibria with
  equilibria for expected utilities over induced outcome distributions.

## Tags

mixed strategies, expected payoffs, nash equilibrium, finite games, probability simplex
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {I : Type*} {A : I → Type*} {V : Type*}

/-- Finite discrete action spaces give every player's payoff a finite expectation under each
independent mixed strategy profile. -/
lemma integrable_payoff [Fintype I] [∀ i, Finite (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, DiscreteMeasurableSpace (A i)] [NormedAddCommGroup V]
    (G : StrategicGame I A V) (i : I) (σ : MixedStrategy A) :
    Integrable (G.payoff i) (Measure.pi (fun j ↦ (σ j : Measure (A j)))) :=
  .of_finite

variable [∀ i, Fintype (A i)]

/-- Each player chooses nonnegative weights summing to one on their finite action space. -/
abbrev FiniteMixedStrategy (A : I → Type*) [∀ i, Fintype (A i)] := ∀ i, FinDist (A i)

section Payoff

variable [Fintype I] [DecidableEq I]

/-- Expected payoff under independent finite action weights. -/
def finiteExpectedPayoff [AddCommMonoid V] [Module ℝ V] (G : StrategicGame I A V) (i : I)
    (σ : FiniteMixedStrategy A) : V := by
  classical
  exact FinDist.expect (FinDist.productD σ) (G.payoff i)

/-- Finite independent expected payoff is the sum of payoffs weighted by the product of each
player's action probabilities. -/
lemma finiteExpectedPayoff_eq_sum [AddCommMonoid V] [Module ℝ V]
    (G : StrategicGame I A V) (i : I) (σ : FiniteMixedStrategy A) :
    G.finiteExpectedPayoff i σ = ∑ a : ∀ j, A j, (∏ j, σ j (a j)) • G.payoff i a := by
  classical
  rfl

/-- A finite game's strategic extension to simplex-valued actions. -/
def finiteMixedExtension [AddCommMonoid V] [Module ℝ V] (G : StrategicGame I A V) :
    StrategicGame I (fun i ↦ FinDist (A i)) V where
  payoff := G.finiteExpectedPayoff

/-- Every unilateral change of probability weights has payoff at most the incumbent payoff. -/
def IsFiniteMixedNash [AddCommMonoid V] [Module ℝ V] [LE V] (G : StrategicGame I A V)
    (σ : FiniteMixedStrategy A) : Prop :=
  G.finiteMixedExtension.IsNash σ

/-- Mixed Nash compares every unilateral change of simplex weights with the incumbent payoff. -/
@[simp] lemma isFiniteMixedNash_iff [AddCommMonoid V] [Module ℝ V] [LE V]
    (G : StrategicGame I A V) (σ : FiniteMixedStrategy A) :
    G.IsFiniteMixedNash σ ↔ ∀ i τ, G.finiteExpectedPayoff i (Function.update σ i τ) ≤
      G.finiteExpectedPayoff i σ := isNash_iff _ _

end Payoff

/-! ### Pure tests for weighted regret pairings

Pair current payoff minus deviation payoff with the difference of scaled mixed actions.
The current masses cancel. The remainder averages a finite table, so testing pure profiles
suffices. This uses neither a Nash comparator nor a zero-sum assumption.
The pure-pair test for two-player zero-sum games was suggested by Svyable on #1813.
-/

section Regret

variable [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)]
  (G : StrategicGame I A ℝ) (σ τ : FiniteMixedStrategy A) (m r c : I → ℝ)

/-- Weighted pairing of negative deviation gains with scaled current minus comparator play. -/
def regretPairing : ℝ :=
  ∑ i, c i * ∑ b, (G.finiteExpectedPayoff i σ -
    G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure b))) *
      (m i * σ i b - r i * τ i b)

/-- At pure play only the comparator-weighted deviation gains remain. -/
def pureRegretEntry (a : ∀ j, A j) : ℝ :=
  ∑ i, c i * r i * ((τ i).expect (fun b ↦ G.payoff i (Function.update a i b)) - G.payoff i a)

omit [∀ i, DecidableEq (A i)] in
private lemma expectedPayoff_replace (i : I) (q : FinDist (A i)) :
    G.finiteExpectedPayoff i (Function.update σ i q) =
      (FinDist.productD σ).expect fun a ↦
        q.expect fun b ↦ G.payoff i (Function.update a i b) := by
  let swap (x : (∀ j, A j) × A i) := (Function.update x.1 i x.2, x.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨a, b⟩
    simp [swap]
  let f (x : (∀ j, A j) × A i) :=
    (∏ j, σ j (x.1 j)) * (q x.2 * G.payoff i (Function.update x.1 i x.2))
  have step (a : ∀ j, A j) (b : A i) :
      f (swap (a, b)) = σ i b *
        ((∏ j, Function.update σ i q j (a j)) * G.payoff i a) := by
    have rest :
        (∏ j ∈ Finset.univ.erase i, σ j (Function.update a i b j)) =
          ∏ j ∈ Finset.univ.erase i, Function.update σ i q j (a j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    unfold f swap
    dsimp only
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j ↦ Function.update σ i q j (a j))
        (Finset.mem_univ i), rest]
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    ring
  have h := (show ((∀ j, A j) × A i) ≃ ((∀ j, A j) × A i) from
    ⟨swap, swap, inv, inv⟩).sum_comp f
  change ∑ x, f (swap x) = ∑ x, f x at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hs : (∑ b, σ i b) = 1 := (σ i).sum_one
  simp only [step, ← Finset.sum_mul, hs, one_mul] at h
  rw [finiteExpectedPayoff_eq_sum]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  exact h

/-- Reweighting a player's pure deviations is equivalent to directly replacing their mixed
action. -/
private lemma avg_deviation (i : I) (q : FinDist (A i)) :
    (∑ b, q b * G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure b))) =
      G.finiteExpectedPayoff i (Function.update σ i q) := by
  simp only [expectedPayoff_replace, FinDist.expect_pure]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    mul_left_comm _ _ _

/-- The regret pairing averages the finite pure table under independent play. In particular,
the current masses `m` do not affect its value. All scales may be signed. -/
theorem regretPairing_eq_expect :
    G.regretPairing σ τ m r c = (FinDist.productD σ).expect (G.pureRegretEntry τ r c) := by
  have block (i : I) (q : FinDist (A i)) (w : ℝ) :
      (∑ b, (G.finiteExpectedPayoff i σ -
          G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure b))) * (w * q b)) =
        w * (G.finiteExpectedPayoff i σ - G.finiteExpectedPayoff i (Function.update σ i q)) := by
    rw [← G.avg_deviation σ i q, mul_sub]
    simp_rw [show ∀ x y z : ℝ, (x - y) * (w * z) = w * x * z - w * (z * y) by
      intros; ring]
    have hq : (∑ b, q b) = 1 := q.sum_one
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq, mul_one]
  have split (i : I) : (∑ b, (G.finiteExpectedPayoff i σ -
      G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure b))) *
        (m i * σ i b - r i * τ i b)) =
      r i * (G.finiteExpectedPayoff i (Function.update σ i (τ i)) -
        G.finiteExpectedPayoff i σ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [block, block, Function.update_eq_self]
    ring
  unfold regretPairing
  simp only [split]
  have dist (d : FinDist (∀ j, A j)) (f : I → (∀ j, A j) → ℝ) :
      d.expect (fun a ↦ ∑ i, f i a) = ∑ i, d.expect (f i) := by
    simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold pureRegretEntry
  rw [dist _ (fun i a ↦ c i * r i *
    ((τ i).expect (fun b ↦ G.payoff i (Function.update a i b)) - G.payoff i a))]
  apply Finset.sum_congr rfl
  intro i _
  rw [expectedPayoff_replace]
  have lin (d : FinDist (∀ j, A j)) (f g : (∀ j, A j) → ℝ) (k : ℝ) :
      d.expect (fun a ↦ k * (f a - g a)) = k * (d.expect f - d.expect g) :=
    (d.expect_smul k (f - g)).trans (congrArg (k * ·) (d.expect_sub f g))
  rw [lin _ (fun a ↦ (τ i).expect (fun b ↦ G.payoff i (Function.update a i b))) (G.payoff i),
    mul_assoc]
  rfl

/-- Every pure entry is attained by the corresponding profile of point masses. -/
theorem regretPairing_pure (a : ∀ j, A j) :
    G.regretPairing (fun j ↦ FinDist.pure (a j)) τ m r c = G.pureRegretEntry τ r c a := by
  rw [regretPairing_eq_expect, FinDist.productD_pure, FinDist.expect_pure]

/-- The global lower bounds of the pairing are exactly those of its finite pure table.
Take `z = 0` for the Minty sign test. -/
theorem le_regretPairing_iff (z : ℝ) :
    (∀ ρ, z ≤ G.regretPairing ρ τ m r c) ↔ ∀ a, z ≤ G.pureRegretEntry τ r c a := by
  constructor
  · intro h a
    rw [← G.regretPairing_pure τ m r c a]
    exact h _
  · intro h ρ
    rw [regretPairing_eq_expect]
    exact (FinDist.expect_const (FinDist.productD ρ) z).symm.le.trans
      (FinDist.expect_mono _ _ _ h)

/-- A pure profile attains the minimum over all independent mixed profiles. -/
theorem exists_pure_regretPairing_min :
    ∃ a, IsLeast (Set.range fun ρ ↦ G.regretPairing ρ τ m r c) (G.pureRegretEntry τ r c a) := by
  obtain ⟨a₀, _⟩ := (FinDist.productD τ).exists_pmf_pos
  have hn : (Finset.univ : Finset (∀ j, A j)).Nonempty := ⟨a₀, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (G.pureRegretEntry τ r c) hn
  refine ⟨a, ⟨_, G.regretPairing_pure τ m r c a⟩, ?_⟩
  rintro _ ⟨ρ, rfl⟩
  exact (G.le_regretPairing_iff τ m r c _).mpr (fun b ↦ ha b (Finset.mem_univ _)) ρ

/-- Independent play minimizes the pairing exactly when every pure profile in the
Cartesian product of the marginal supports minimizes the pure table. The scales
may be signed and the comparator need not be an equilibrium. -/
theorem isLeast_regretPairing_iff :
    IsLeast (Set.range fun ρ ↦ G.regretPairing ρ τ m r c) (G.regretPairing σ τ m r c) ↔
      ∀ a : ∀ i, A i, (∀ i, 0 < σ i (a i)) →
        ∀ b, G.pureRegretEntry τ r c a ≤ G.pureRegretEntry τ r c b := by
  let f := G.pureRegretEntry τ r c
  let d := FinDist.productD σ
  have pos (a : ∀ i, A i) : 0 < d.pmf a ↔ ∀ i, 0 < σ i (a i) := by
    change 0 < ∏ i, σ i (a i) ↔ _
    constructor
    · intro hp i
      by_contra! hn
      exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
        (le_antisymm hn ((σ i).nonneg _)))
    · exact fun h ↦ Finset.prod_pos fun i _ ↦ h i
  have opt : (∀ a, 0 < d.pmf a → ∀ b, f a ≤ f b) ↔
      ∀ q : FinDist (∀ i, A i), d.expect f ≤ q.expect f := by
    simpa only [FinDist.expect_eq_sum, smul_eq_mul, mul_neg, Finset.sum_neg_distrib,
      neg_le_neg_iff] using
        (FinDist.forall_pmf_pos_le_iff_forall_expect_le (d := d) (f := fun a ↦ -f a))
  simp_rw [pos] at opt
  refine Iff.trans ?_ opt.symm
  constructor
  · intro h q
    have hmin := (G.le_regretPairing_iff τ m r c _).mp fun ρ ↦ h.2 ⟨ρ, rfl⟩
    rw [regretPairing_eq_expect] at hmin
    exact (q.expect_const _).symm.le.trans (q.expect_mono _ _ hmin)
  · intro h
    refine ⟨⟨σ, rfl⟩, ?_⟩
    rintro _ ⟨ρ, rfl⟩
    simp only [regretPairing_eq_expect]
    exact h _

end Regret

/-- For two zero-sum players, each pure test uses just the row payoff, the payoff against
the comparator's column, and the comparator's payoff against the current column. -/
theorem pureRegretEntry_zero_sum {B : Fin 2 → Type*} [∀ i, Fintype (B i)]
    (H : StrategicGame (Fin 2) B ℝ) (hz : ∀ a, H.payoff 1 a = -H.payoff 0 a)
    (ρ : FiniteMixedStrategy B) (s w : Fin 2 → ℝ) (a : ∀ j, B j) :
    H.pureRegretEntry ρ s w a =
      w 0 * s 0 * (ρ 0).expect (fun b ↦ H.payoff 0 (Function.update a 0 b)) -
      w 1 * s 1 * (ρ 1).expect (fun b ↦ H.payoff 0 (Function.update a 1 b)) +
      (w 1 * s 1 - w 0 * s 0) * H.payoff 0 a := by
  simp only [pureRegretEntry, Fin.sum_univ_two, hz, FinDist.expect_eq_sum, smul_eq_mul,
    mul_neg, Finset.sum_neg_distrib]
  ring

section Measurable

variable [∀ i, MeasurableSpace (A i)] [∀ i, DiscreteMeasurableSpace (A i)]

/-- The simplex profile corresponding to a profile of probability measures. -/
def toSimplex (σ : MixedStrategy A) : FiniteMixedStrategy A :=
  fun i ↦ ProbabilityMeasure.equivStdSimplex (σ i)

/-- The independent action laws represented by a profile of simplex weights. -/
def toProbability (σ : FiniteMixedStrategy A) : MixedStrategy A :=
  fun i ↦ ProbabilityMeasure.equivStdSimplex.symm (σ i)

/-- Converting simplex weights to probability measures and back preserves the profile. -/
@[simp] lemma toSimplex_toProbability (σ : FiniteMixedStrategy A) :
    toSimplex (toProbability σ) = σ := by
  funext i
  exact Equiv.apply_symm_apply _ _

/-- Converting probability measures to simplex weights and back preserves the profile. -/
@[simp] lemma toProbability_toSimplex (σ : MixedStrategy A) :
    toProbability (toSimplex σ) = σ := by
  funext i
  exact Equiv.symm_apply_apply _ _

variable [DecidableEq I]

/-- Converting to simplex weights commutes with replacing one player's mixed action. -/
@[simp] lemma toSimplex_update (σ : MixedStrategy A) (i : I)
    (τ : ProbabilityMeasure (A i)) :
    toSimplex (Function.update σ i τ) =
      Function.update (toSimplex σ) i (ProbabilityMeasure.equivStdSimplex τ) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [toSimplex]
  · simp [toSimplex, Function.update_of_ne h]

/-- Converting to probability measures commutes with replacing one player's mixed action. -/
@[simp] lemma toProbability_update (σ : FiniteMixedStrategy A) (i : I) (τ : FinDist (A i)) :
    toProbability (Function.update σ i τ) =
      Function.update (toProbability σ) i (ProbabilityMeasure.equivStdSimplex.symm τ) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [toProbability]
  · simp [toProbability, Function.update_of_ne h]

variable [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Finite expected utility is a sum of payoffs weighted by the product of action probabilities. -/
lemma mixedExtension_payoff_eq_finiteExpectedPayoff (G : StrategicGame I A V) (i : I)
    (σ : MixedStrategy A) :
    G.mixedExtension.payoff i σ = G.finiteExpectedPayoff i (toSimplex σ) := by
  classical
  change (∫ a, G.payoff i a ∂Measure.pi (fun j ↦ (σ j : Measure (A j)))) = _
  rw [integral_fintype (G.integrable_payoff i σ)]
  rw [finiteExpectedPayoff_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change (Measure.pi (fun j ↦ (σ j : Measure (A j)))).real {a} =
    ∏ j, (ProbabilityMeasure.equivStdSimplex (σ j)) (a j)
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact (σ j).measureReal_eq_coe_coeFn {a j}

/-- The probability-measure and simplex extensions assign equal payoffs to corresponding
profiles. -/
lemma finiteMixedExtension_payoff_eq_mixedExtension (G : StrategicGame I A V) (i : I)
    (σ : FiniteMixedStrategy A) :
    G.finiteMixedExtension.payoff i σ = G.mixedExtension.payoff i (toProbability σ) := by
  rw [mixedExtension_payoff_eq_finiteExpectedPayoff, toSimplex_toProbability]
  rfl

/-- A simplex profile is a mixed Nash equilibrium exactly when its probability-measure profile has
integrable payoffs and withstands every integrable unilateral deviation. -/
theorem isFiniteMixedNash_iff_isMixedNash [LE V] (G : StrategicGame I A V)
    (σ : FiniteMixedStrategy A) :
    G.IsFiniteMixedNash σ ↔ G.IsMixedNash (toProbability σ) := by
  rw [G.isMixedNash_iff_isNash_of_integrable (toProbability σ)
    (fun i τ ↦ G.integrable_payoff i (Function.update (toProbability σ) i τ))]
  exact isNash_iff_of_actionEquiv G.finiteMixedExtension G.mixedExtension
    (fun _ ↦ ProbabilityMeasure.equivStdSimplex.symm)
    (finiteMixedExtension_payoff_eq_mixedExtension G) σ

variable {O : Type*} [MeasurableSpace O] [MeasurableSpace V] [BorelSpace V]

/-- Finite simplex expected utility agrees with the induced distribution over arbitrary outcomes. -/
lemma finiteExpectedPayoff_eq_ofOutcome_mixed_payoff (H : OutcomeGame I A O)
    (P : PayoffStructure I O V) [H.Measurable] [P.Measurable] (i : I) (σ : FiniteMixedStrategy A) :
    (ofOutcome H P).finiteExpectedPayoff i σ =
      (ofOutcome H.mixed P.expected).payoff i (toProbability σ) := by
  change (ofOutcome H P).finiteMixedExtension.payoff i σ = _
  rw [finiteMixedExtension_payoff_eq_mixedExtension]
  change (∫ a, P.payoff i (H.outcome a) ∂Measure.pi (fun j ↦
    (toProbability σ j : Measure (A j)))) =
    ∫ o, P.payoff i o ∂((ProbabilityMeasure.pi (toProbability σ)).map
      H.outcome : ProbabilityMeasure O)
  rw [ProbabilityMeasure.toMeasure_map]
  have hmeas : AEStronglyMeasurable (P.payoff i)
      (Measure.map H.outcome (ProbabilityMeasure.pi (toProbability σ))) := by
    refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨(P.measurable_payoff i).aemeasurable,
        Set.range (fun a ↦ P.payoff i (H.outcome a)), (Set.finite_range _).isSeparable, ?_⟩
    exact (ae_map_iff H.measurable_outcome.aemeasurable
      ((Set.finite_range _).measurableSet.preimage (P.measurable_payoff i))).mpr
      (Filter.Eventually.of_forall fun a ↦ Set.mem_range_self a)
  rw [integral_map H.measurable_outcome.aemeasurable hmeas]
  rfl

/-- Mixed Nash equilibrium agrees between the simplex and outcome-distribution representations. -/
theorem isFiniteMixedNash_iff_ofOutcome_mixed_isNash [LE V] (H : OutcomeGame I A O)
    (P : PayoffStructure I O V) [H.Measurable] [P.Measurable] (σ : FiniteMixedStrategy A) :
    (ofOutcome H P).IsFiniteMixedNash σ ↔
      (ofOutcome H.mixed P.expected).IsNash (toProbability σ) := by
  exact isNash_iff_of_actionEquiv (ofOutcome H P).finiteMixedExtension
    (ofOutcome H.mixed P.expected) (fun _ ↦ ProbabilityMeasure.equivStdSimplex.symm)
    (finiteExpectedPayoff_eq_ofOutcome_mixed_payoff H P) σ

end Measurable

end MathEconLib.GameTheory.StrategicGame
