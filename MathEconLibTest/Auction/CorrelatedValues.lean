/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Auction.Typeclasses
public import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.FinCases
import Mathlib.Probability.Independence.Integration

/-!
# Correlated values distinguish marginal averages from interim incentives

Both bidders have the same Bernoulli value. The mechanism allocates nothing and charges each bidder
`(2 * b₀ - 1) * (2 * b₁ - 1)`. Averaging over the unconditional opponent law makes every fixed
report's expected payment zero. Conditional on either realized value, truthful reporting costs one
and the opposite report earns one. Truthful realized revenue is two.

This regression records the counterexample behind maintenance issue #209.
-/

@[expose] public noncomputable section

open MathEconLib MathEconLib.Probability MeasureTheory ProbabilityTheory
open MathEconLib.GameTheory.BayesianPrior

namespace MathEconLibTest.CorrelatedValues

local instance : MeasureSpace Bool where
  toMeasurableSpace := ⊤
  volume := @FinDist.toMeasure Bool _ ⊤ FinDist.uniform

local instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

local instance : IsProbabilityMeasure (volume : Measure Bool) := inferInstanceAs
  (IsProbabilityMeasure (FinDist.uniform : FinDist Bool).toMeasure)

/-- Integration is the average over the two equally likely states. -/
lemma integral_bool (f : Bool → ℝ) : ∫ ω, f ω = (f false + f true) / 2 := by
  change (∫ ω, f ω ∂(FinDist.uniform : FinDist Bool).toMeasure) = _
  rw [← FinDist.expect_eq_integral]
  simp only [FinDist.expect, FinDist.uniform_pmf, smul_eq_mul, Fintype.sum_bool,
    Fintype.card_bool]
  ring

/-- A fair Bernoulli value. -/
def value (ω : Bool) : ℝ := if ω then 1 else 0

/-- Zero allocation and a payment depending on both reports, with perfectly correlated values. -/
def auction : MathEconLib.Auction Bool 2 where
  rules.outcome _ _ := 0
  rules.transfer _ b := -((2 * b 0 - 1) * (2 * b 1 - 1))
  outcome_measurable _ := measurable_const
  θmin _ := 0
  θmax _ := 1
  θ _ := value
  θ_measurable _ := measurable_of_countable _

/-- Both realized values lie in the declared interval. -/
instance bounded_types : auction.HasBoundedTypes where
  θ_in i ω := by cases ω <;> norm_num [auction, value]

/-- The counterexample uses a measurable polynomial payment rule. -/
lemma payment_measurable (i : Fin 2) : Measurable (auction.rules.payment i) := by
  change Measurable (fun b : Fin 2 → ℝ ↦ -(-((2 * b 0 - 1) * (2 * b 1 - 1))))
  fun_prop

/-- Finite support makes every realized payment integrable. -/
lemma payment_integrable (i : Fin 2) :
    Integrable (fun ω ↦ auction.rules.payment i (auction.θ · ω)) := Integrable.of_finite

/-- Every fixed report has zero expected payment under the unconditional opponent law. -/
lemma marginal_payment (i : Fin 2) (b : ℝ) : auction.p i b = 0 := by
  simp only [Auction.p, Auction.p_strat, integral_bool]
  fin_cases i <;> simp [auction, Mechanism.payment, value] <;> ring

/-- The unconditional allocation is zero. -/
lemma marginal_allocation (i : Fin 2) (b : ℝ) : auction.q i b = 0 := by
  simp [Auction.q, Auction.q_strat, auction]

/-- All the incentive inequalities in the old, unrestricted BIC definition hold. -/
theorem old_bic_inequalities (i : Fin 2) (s s' : ℝ) :
    s * auction.q i s' - auction.p i s' ≤ auction.U i s := by
  simp [Auction.U, marginal_payment, marginal_allocation]

/-- The old revenue definition reports zero. -/
theorem old_expectedRevenue :
    (∫ ω, ∑ i : Fin 2, auction.p i (auction.θ i ω)) = 0 := by
  simp [marginal_payment]

/-- Under truthful reporting each bidder is charged one in either state. -/
lemma truthful_payment (i : Fin 2) (ω : Bool) :
    auction.rules.payment i (auction.θ · ω) = 1 := by
  cases ω <;> norm_num [auction, Mechanism.payment, value]

/-- Reversing either bidder's report changes its payment to negative one. -/
lemma deviating_payment (i : Fin 2) (ω : Bool) :
    auction.rules.payment i
      (Function.update (auction.θ · ω) i (1 - value ω)) = -1 := by
  fin_cases i <;> cases ω <;> norm_num [auction, Mechanism.payment, value]

/-- In each state the feasible opposite report strictly improves either bidder's utility. -/
theorem profitable_deviation (i : Fin 2) (ω : Bool) :
    auction.θ i ω * auction.rules.outcome (auction.θ · ω) i -
        auction.rules.payment i (auction.θ · ω) <
      auction.θ i ω *
          auction.rules.outcome (Function.update (auction.θ · ω) i (1 - value ω)) i -
        auction.rules.payment i
          (Function.update (auction.θ · ω) i (1 - value ω)) := by
  rw [truthful_payment, deviating_payment]
  norm_num [auction]

/-- The opposite report belongs to the stated type interval in either state. -/
lemma deviation_mem_interval (i : Fin 2) (ω : Bool) :
    1 - value ω ∈ auction.interval i := by
  cases ω <;> norm_num [Auction.interval, auction, value]

/-- Each bidder's own value uniquely determines the state, so the deviation uses only own
information. -/
lemma state_determined_by_value (i : Fin 2) {ω ω' : Bool}
    (h : auction.θ i ω = auction.θ i ω') : ω = ω' := by
  cases ω <;> cases ω' <;> norm_num [auction, value] at *

/-- The values are not independent: their joint second moment is one half, not one quarter. -/
theorem not_independent : ¬ auction.HasIndependentTypes := by
  intro h
  have hXY := h.θ_indep.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hh := hXY.integral_fun_mul_eq_mul_integral
    (auction.θ_measurable 0).aestronglyMeasurable
    (auction.θ_measurable 1).aestronglyMeasurable
  simp only [integral_bool] at hh
  norm_num [auction, value] at hh

/-- A selected conditional-belief version for any auction whose values all equal the state.
At every real true type `s`, opponents have that same value. The disintegration identity checks
agreement with the actual correlated prior. -/
def diagonalBeliefs (A : MathEconLib.Auction Bool 2)
    (hθ : ∀ i ω, A.θ i ω = value ω) : ConditionalBeliefs A.typeLaw where
  opponents i := Kernel.deterministic (fun s _ ↦ s)
    (Measurable.of_eval fun _ ↦ measurable_id)
  isMarkov _ := inferInstance
  disintegrates i := by
    rw [Measure.compProd_deterministic]
    simp only [marginalType, Auction.typeLaw]
    rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_eval A.θ_measurable)]
    rw [Measure.map_map (show Measurable (fun s : ℝ ↦
        (s, fun _ : {j : Fin 2 // j ≠ i} ↦ s)) from
          measurable_id.prodMk (Measurable.of_eval fun _ ↦ measurable_id))
      ((measurable_pi_apply i).comp (Measurable.of_eval A.θ_measurable))]
    rw [Measure.map_map ((measurable_pi_apply i).prodMk (measurable_drop i))
      (Measurable.of_eval A.θ_measurable)]
    congr 1
    funext ω
    change (A.θ i ω, fun _ : {j : Fin 2 // j ≠ i} ↦ A.θ i ω) =
      (A.θ i ω, fun j ↦ A.θ j.val ω)
    congr 1
    funext j
    exact (hθ i ω).trans (hθ j ω).symm

/-- Every compatible belief version agrees with the diagonal version at both realized types:
each underlying state has strictly positive probability. -/
lemma beliefs_at_realized_type (A : MathEconLib.Auction Bool 2)
    (hθ : ∀ i ω, A.θ i ω = value ω) (B : ConditionalBeliefs A.typeLaw)
    (i : Fin 2) (ω : Bool) :
    B.opponents i (value ω) = (diagonalBeliefs A hθ).opponents i (value ω) := by
  have h₁ := ae_of_ae_map (measurable_pi_apply i).aemeasurable
    (B.ae_eq (diagonalBeliefs A hθ) i)
  have h₂ := ae_of_ae_map (Measurable.of_eval A.θ_measurable).aemeasurable h₁
  have hatom : (volume : Measure Bool) {ω} ≠ 0 := by
    change (FinDist.uniform : FinDist Bool).toMeasure {ω} ≠ 0
    rw [FinDist.toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]
    unfold FinDist.toPMF
    change ENNReal.ofReal ((FinDist.uniform : FinDist Bool).pmf ω) ≠ 0
    simp [FinDist.pmf_eq_coe]
  simpa only [hθ] using (ae_iff_of_countable.mp h₂ ω hatom)

/-- The profitable deviation is rejected for every belief version disintegrating this prior;
it occurs at the positive-probability type one, not at a null type. -/
theorem not_bic_of_any_beliefs (B : ConditionalBeliefs auction.typeLaw) : ¬ auction.BIC B := by
  intro h
  have heq := beliefs_at_realized_type auction (fun _ _ ↦ rfl) B 0 true
  simp only [value, ↓reduceIte] at heq
  have hh := h.bic 0 1 (by norm_num [Auction.interval, auction])
    0 (by norm_num [Auction.interval, auction])
  norm_num [Auction.conditionalUtility,
    Mechanism.DirectMechanism.Quasilinear.interimUtility_eq_integral, heq,
    diagonalBeliefs, Kernel.deterministic_apply, Auction.valuationEnvironment,
    Mechanism.QuasilinearEnvironment.ofPrivate,
    auction, GameTheory.BayesianPrior.insert, Equiv.piSplitAt] at hh

/-- The originally selected diagonal version is a particular case of the version-uniform
counterexample; BIC itself has no independence prerequisite. -/
theorem not_bic : ¬ auction.BIC (diagonalBeliefs auction (fun _ _ ↦ rfl)) :=
  not_bic_of_any_beliefs _

/-- The old marginal participation inequality accepts the bad correlated mechanism. -/
theorem old_marginal_ir : auction.MarginalIR := by
  intro i s _
  simp [Auction.U, marginal_payment, marginal_allocation]

/-- Conditional interim IR rejects its negative truthful utility. -/
theorem not_interim_ir : ¬ auction.InterimIR (diagonalBeliefs auction (fun _ _ ↦ rfl)) := by
  intro h
  have hh := h.2 0 1 (by norm_num [Auction.interval, auction])
  norm_num [Auction.conditionalUtility,
    Mechanism.DirectMechanism.Quasilinear.interimUtility_eq_integral,
    diagonalBeliefs, Kernel.deterministic_apply, Auction.valuationEnvironment,
    Mechanism.QuasilinearEnvironment.ofPrivate, auction,
    GameTheory.BayesianPrior.insert, Equiv.piSplitAt] at hh

/-- Actual expected truthful revenue is two under the correlated joint law. -/
theorem realized_revenue :
    (∫ ω, auction.rules.revenue (auction.θ · ω)) = 2 := by
  rw [integral_bool]
  simp only [Mechanism.revenue_eq_sum_payment, truthful_payment]
  norm_num

/-- The repaired expected-revenue definition returns the realized joint revenue. -/
theorem expectedRevenue_two : auction.expectedRevenue = 2 := realized_revenue

/-- A correlated truthful mechanism: no allocation, and each bidder pays squared disagreement
with the other bidder's report. -/
def squareAuction : MathEconLib.Auction Bool 2 where
  rules.outcome _ _ := 0
  rules.transfer _ b := -((b 0 - b 1) ^ 2)
  outcome_measurable _ := measurable_const
  θmin _ := 0
  θmax _ := 1
  θ _ := value
  θ_measurable _ := measurable_of_countable _

/-- Conditional utility is a negative square for every real true type and report, including
unrealized interior types under the selected diagonal-belief version. -/
lemma square_utility (i : Fin 2) (s r : ℝ) :
    squareAuction.conditionalUtility (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) i s r =
      -((r - s) ^ 2) := by
  rw [Auction.conditionalUtility, Mechanism.DirectMechanism.Quasilinear.interimUtility_eq_integral]
  fin_cases i <;>
    simp [diagonalBeliefs, Kernel.deterministic_apply, squareAuction,
      Auction.valuationEnvironment, Mechanism.QuasilinearEnvironment.ofPrivate,
      GameTheory.BayesianPrior.insert, Equiv.piSplitAt]
  ring

private abbrev squareEnv := Auction.valuationEnvironment 2

private abbrev squareGame := squareAuction.rules.inducedBayesianGame squareEnv

private abbrev squareTruth :=
  Mechanism.DirectMechanism.Quasilinear.truthfulStrategy squareEnv squareAuction.rules

/-- The squared-disagreement mechanism is truthful over the full report continuum. -/
private theorem square_full_bic : Mechanism.DirectMechanism.Quasilinear.IsBIC squareEnv
    squareAuction.rules squareAuction.typeLaw
    (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) := by
  refine ⟨?_, ?_⟩
  · intro i s _ r _
    simp only [diagonalBeliefs, Kernel.deterministic_apply]
    apply integrable_dirac
    simp
  · intro i s _ r _
    change squareAuction.conditionalUtility (diagonalBeliefs squareAuction (fun _ _ ↦ rfl))
      i s r ≤ squareAuction.conditionalUtility
        (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) i s s
    rw [square_utility, square_utility]
    nlinarith [sq_nonneg (r - s)]

/-- Full-space BIC supplies the auction's comparisons on its declared intervals. -/
theorem square_bic : squareAuction.BIC (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) :=
  ⟨fun i s _ r _ ↦ square_full_bic.integrable i s (Set.mem_univ _) r (Set.mem_univ _),
    fun i s _ r _ ↦ square_full_bic.bic i s (Set.mem_univ _) r (Set.mem_univ _)⟩

private lemma square_payoff (i : Fin 2) (a θ : Fin 2 → ℝ) :
    squareGame.payoff i a θ = -((a 0 - a 1) ^ 2) := by
  simp [squareGame, squareEnv, squareAuction, Auction.valuationEnvironment,
    Mechanism.inducedBayesianGame, Mechanism.QuasilinearEnvironment.utility]

/-- Truthful ex-ante equilibrium under the joint law, shared by both belief versions below. -/
private theorem square_truthful_isBNE : squareGame.IsBNE squareAuction.typeLaw squareTruth := by
  apply Mechanism.DirectMechanism.Quasilinear.IsBIC.isBNE squareEnv squareAuction.rules
    squareAuction.typeLaw (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) square_full_bic
  · intro i
    simp only [square_payoff]
    have h0 : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
      (measurable_pi_apply _).comp measurable_fst
    have h1 : Measurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) :=
      (measurable_pi_apply _).comp measurable_fst
    exact ((h0.sub h1).pow_const 2).neg
  · intro i
    change Integrable (fun θ : Fin 2 → ℝ ↦ squareGame.payoff i θ θ) squareAuction.typeLaw
    apply (integrable_map_measure
      (by simp only [square_payoff]; fun_prop : AEStronglyMeasurable
        (fun θ : Fin 2 → ℝ ↦ squareGame.payoff i θ θ) squareAuction.typeLaw)
      (Measurable.of_eval squareAuction.θ_measurable).aemeasurable).mpr
    exact Integrable.of_finite

/-- Change the selected opponent value only at the unrealized own type one half. -/
def nullTypeValue (s : ℝ) : ℝ := if s = 1 / 2 then 0 else s

lemma measurable_nullTypeValue : Measurable nullTypeValue :=
  measurable_const.piecewise (measurableSet_singleton (1 / 2 : ℝ)) measurable_id

/-- The alternate version has the same disintegration: both positive-probability types keep
their diagonal beliefs. Only the marginally null type one half is changed. -/
def nullTypeBeliefs : ConditionalBeliefs squareAuction.typeLaw where
  opponents i := Kernel.deterministic (fun s _ ↦ nullTypeValue s)
    (Measurable.of_eval fun _ ↦ measurable_nullTypeValue)
  isMarkov _ := inferInstance
  disintegrates i := by
    rw [Measure.compProd_deterministic]
    simp only [marginalType, Auction.typeLaw]
    rw [Measure.map_map (measurable_pi_apply i)
      (Measurable.of_eval squareAuction.θ_measurable)]
    rw [Measure.map_map (show Measurable (fun s : ℝ ↦
        (s, fun _ : {j : Fin 2 // j ≠ i} ↦ nullTypeValue s)) from
          measurable_id.prodMk (Measurable.of_eval fun _ ↦ measurable_nullTypeValue))
      ((measurable_pi_apply i).comp (Measurable.of_eval squareAuction.θ_measurable))]
    rw [Measure.map_map ((measurable_pi_apply i).prodMk (measurable_drop i))
      (Measurable.of_eval squareAuction.θ_measurable)]
    congr 1
    funext ω
    cases ω <;> simp [squareAuction, value, nullTypeValue] <;> rfl

/-- The changed own type has zero marginal probability. -/
theorem half_is_null (i : Fin 2) :
    marginalType squareAuction.typeLaw i {(1 / 2 : ℝ)} = 0 := by
  rw [marginalType, Auction.typeLaw,
    Measure.map_map (measurable_pi_apply i)
      (Measurable.of_eval squareAuction.θ_measurable)]
  change (Measure.map (squareAuction.θ i) volume) {(1 / 2 : ℝ)} = 0
  rw [Measure.map_apply (squareAuction.θ_measurable i) (measurableSet_singleton _)]
  have hempty : (squareAuction.θ i) ⁻¹' {(1 / 2 : ℝ)} = ∅ := by
    ext ω
    cases ω <;> norm_num [squareAuction, value]
  rw [hempty, measure_empty]

/-- Outside that one null type, the two versions agree pointwise. -/
lemma nullTypeBeliefs_eq (i : Fin 2) (s : ℝ) (hs : s ≠ 1 / 2) :
    nullTypeBeliefs.opponents i s =
      (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)).opponents i s := by
  simp only [nullTypeBeliefs, diagonalBeliefs, Kernel.deterministic_apply, nullTypeValue,
    ite_eq_right hs]

/-- At own type one half, the alternate version expects the opponent to report zero. -/
lemma nullType_utility (i : Fin 2) (r : ℝ) :
    squareAuction.conditionalUtility nullTypeBeliefs i (1 / 2) r = -(r ^ 2) := by
  rw [Auction.conditionalUtility, Mechanism.DirectMechanism.Quasilinear.interimUtility_eq_integral]
  fin_cases i <;>
    simp [nullTypeBeliefs, Kernel.deterministic_apply, nullTypeValue, squareAuction,
      Auction.valuationEnvironment, Mechanism.QuasilinearEnvironment.ofPrivate,
      GameTheory.BayesianPrior.insert, Equiv.piSplitAt]

/-- Altering only null-type beliefs breaks pointwise BIC: reporting zero improves utility
from minus one quarter to zero at the declared true type one half. -/
theorem square_not_bic_nullTypeBeliefs : ¬ squareAuction.BIC nullTypeBeliefs := by
  intro h
  have hh := h.bic 0 (1 / 2) (by norm_num [Auction.interval, squareAuction])
    0 (by norm_num [Auction.interval, squareAuction])
  change squareAuction.conditionalUtility nullTypeBeliefs 0 (1 / 2) 0 ≤
    squareAuction.conditionalUtility nullTypeBeliefs 0 (1 / 2) (1 / 2) at hh
  rw [nullType_utility, nullType_utility] at hh
  norm_num at hh

/-- The changed belief version breaks full-space generic BIC in the same ex-ante game. -/
private theorem square_not_mechanism_bic_nullTypeBeliefs :
    ¬ squareAuction.rules.IsBIC squareEnv.consequenceUtility
      squareAuction.typeLaw nullTypeBeliefs squareTruth := by
  intro h
  have hfull := (Mechanism.DirectMechanism.Quasilinear.isBIC_iff_mechanism_isBIC
    squareEnv squareAuction.rules squareAuction.typeLaw nullTypeBeliefs).mpr h
  exact square_not_bic_nullTypeBeliefs
    ⟨fun i s _ r _ ↦ hfull.integrable i s (Set.mem_univ _) r (Set.mem_univ _),
      fun i s _ r _ ↦ hfull.bic i s (Set.mem_univ _) r (Set.mem_univ _)⟩

/-- The correlated positive control is outside IPV, although it satisfies quasilinear BIC. -/
theorem square_not_ipv : ¬ squareAuction.IsIPV := by
  intro h
  exact not_independent ⟨h.θ_indep⟩

/-- Conditional participation accepts the truthful correlated positive control. -/
theorem square_interim_ir :
    squareAuction.InterimIR (diagonalBeliefs squareAuction (fun _ _ ↦ rfl)) := by
  refine ⟨fun i s hs ↦ square_bic.integrable i s hs s hs, ?_⟩
  intro i s _
  rw [square_utility]
  simp

/-- Its old marginal participation inequality incorrectly rejects truthful utility zero. -/
theorem square_not_marginal_ir : ¬ squareAuction.MarginalIR := by
  intro h
  have hh := h 0 0 (by norm_num [Auction.interval, squareAuction])
  norm_num [Auction.U, Auction.q, Auction.q_strat, Auction.p, Auction.p_strat,
    integral_bool, squareAuction, Mechanism.payment, value] at hh

/-- The old marginal inequalities reject this genuinely BIC mechanism at a supported type and
an interior report. This is the audit's false negative, independently of the false-positive test. -/
theorem square_marginal_false_negative :
    ¬ (∀ i, ∀ s ∈ squareAuction.interval i, ∀ r ∈ squareAuction.interval i,
      s * squareAuction.q i r - squareAuction.p i r ≤ squareAuction.U i s) := by
  intro h
  have hh := h 0 0 (by norm_num [Auction.interval, squareAuction])
    (1 / 2) (by norm_num [Auction.interval, squareAuction])
  norm_num [Auction.U, Auction.q, Auction.q_strat, Auction.p, Auction.p_strat,
    integral_bool, squareAuction, Mechanism.payment, value] at hh

end MathEconLibTest.CorrelatedValues
