/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.ExpectedExternality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval

/-!
# AGV for two goods with interval types

A buyer and a seller each report a pair of values or costs in `[0, 1]`. The four coordinates are
independent and uniform. Values and costs add across goods, and any subset of the goods can trade.
The efficient rule trades each good whenever its reported value is at least its reported cost.

The value and welfare slices are measurable and bounded, so the integrability guards hold for
every type and report, including endpoints. The AGV mechanism is Bayesian incentive compatible
on these closed type spaces and exactly budget balanced at every report profile.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Mechanism.ExpectedExternalityIntervals

open MeasureTheory MathEconLib.GameTheory.BayesianPrior
open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open scoped BigOperators

/-- The uniform law on the closed unit interval. -/
def uniformUnitInterval : Measure unitInterval := volume.comap Subtype.val

instance : IsProbabilityMeasure uniformUnitInterval := by
  constructor
  rw [uniformUnitInterval, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  simp

variable {K : Type} [Fintype K]

/-- Each trader reports one unit-interval value or cost for each good. -/
abbrev Types (K : Type) : Bool → Type := fun _ ↦ K → unitInterval

/-- A trader has independent uniform coordinates across goods. -/
def traderLaw (K : Type) [Fintype K] : Measure (K → unitInterval) :=
  Measure.pi fun _ ↦ uniformUnitInterval

instance : IsProbabilityMeasure (traderLaw K) := by
  unfold traderLaw
  infer_instance

/-- Types of the buyer and seller are drawn independently from the same law. -/
def prior (K : Type) [Fintype K] : Measure (Profile (Types K)) :=
  Measure.pi fun _ ↦ traderLaw K

instance : IsProbabilityMeasure (prior K) := by
  unfold prior
  infer_instance

/-- Each trader's own type is independent of the other trader's type. -/
theorem prior_independent : IsIndependentOfOpponents (prior K) :=
  isIndependentOfOpponents_pi _

/-- For a traded good the buyer (`false`) gets its value and the seller (`true`) incurs its cost.
Without trade both values are zero. -/
def unitValue (i : Bool) (t : unitInterval) (trade : Bool) : ℝ :=
  if trade then (if i then -(t : ℝ) else t) else 0

/-- The private values are additive across goods. -/
def environment (K : Type) [Fintype K] : QuasilinearEnvironment Bool (Types K) (K → Bool) :=
  .ofPrivate fun i t o ↦ ∑ k, unitValue i (t k) (o k)

/-- Trade each good whose reported value is at least its reported cost. -/
def efficientTrade (θ : Profile (Types K)) (k : K) : Bool :=
  if (θ true k : ℝ) ≤ θ false k then true else false

omit [Fintype K] in
private theorem measurable_efficientTrade_apply (k : K) :
    Measurable (fun θ : Profile (Types K) ↦ efficientTrade θ k) := by
  have h (i : Bool) : Measurable (fun θ : Profile (Types K) ↦ (θ i k : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  exact Measurable.ite (measurableSet_le (h true) (h false)) measurable_const measurable_const

private theorem integrable_unitValue {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] (i : Bool) {t : X → unitInterval} (ht : Measurable t)
    {b : X → Bool} (hb : Measurable b) : Integrable (fun x ↦ unitValue i (t x) (b x)) m := by
  have hmeas : Measurable (fun x ↦ unitValue i (t x) (b x)) := by
    have ht' : Measurable (fun x ↦ (t x : ℝ)) := measurable_subtype_coe.comp ht
    refine Measurable.ite ((measurableSet_singleton true).preimage hb) ?_ measurable_const
    cases i
    · exact ht'
    · exact ht'.neg
  refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  cases i <;> cases b x <;>
    simp [unitValue, Real.norm_eq_abs, abs_of_nonneg (t x).property.1, (t x).property.2]

private theorem integrable_value {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] (i : Bool) {θ ψ : X → Profile (Types K)}
    (hθ : Measurable θ) (hψ : Measurable ψ) :
    Integrable (fun x ↦ (environment K).value i (θ x) (efficientTrade (ψ x))) m := by
  change Integrable (fun x ↦ ∑ k, unitValue i (θ x i k) (efficientTrade (ψ x) k)) m
  exact integrable_finsetSum _ fun k _ ↦ integrable_unitValue i
    (((measurable_pi_apply k).comp (measurable_pi_apply i)).comp hθ)
    ((measurable_efficientTrade_apply k).comp hψ)

private theorem integrable_welfareExcl {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsFiniteMeasure m] (i : Bool) {θ : X → Profile (Types K)} (hθ : Measurable θ) :
    Integrable (fun x ↦ (environment K).welfareExcl i (θ x) (efficientTrade (θ x))) m := by
  exact integrable_finsetSum _ fun j _ ↦ integrable_value j hθ hθ

omit [Fintype K] in
private theorem measurable_insert_type (i : Bool) (s : Types K i) :
    Measurable (insert i s : OpponentProfile (Types K) i → Profile (Types K)) :=
  (measurable_insert i).comp (measurable_const.prodMk measurable_id)

private theorem integrableOn :
    ExpectedGrovesIntegrableOn (environment K) (prior K) efficientTrade (fun _ ↦ Set.univ) := by
  constructor
  · intro i s _ r _
    exact integrable_value i (measurable_insert_type i s) (measurable_insert_type i r)
  · intro i r _
    exact integrable_welfareExcl i (measurable_insert_type i r)

private theorem total_eq_sum (θ : Profile (Types K)) (o : K → Bool) :
    (environment K).totalValue θ o = ∑ k, (if o k then (θ false k : ℝ) - θ true k else 0) := by
  change (∑ i : Bool, ∑ k, unitValue i (θ i k) (o k)) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  cases o k <;> simp [unitValue, sub_eq_add_neg, add_comm]

private theorem trade_maximizes :
    IsTotalValueMaximizingOn (environment K) (agv (environment K) (prior K) efficientTrade)
      Set.univ := by
  rw [isTotalValueMaximizingOn_iff]
  intro θ
  refine ⟨trivial, fun o _ ↦ ?_⟩
  change (environment K).totalValue θ o ≤ (environment K).totalValue θ (efficientTrade θ)
  simp only [total_eq_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : (θ true k : ℝ) ≤ θ false k
  · simp only [efficientTrade, ite_eq_left h]
    cases o k
    · exact sub_nonneg.mpr h
    · exact le_rfl
  · simp only [efficientTrade, ite_eq_right h]
    cases o k
    · exact le_rfl
    · exact sub_nonpos.mpr (le_of_not_ge h)

/-- The AGV mechanism for the buyer and seller trading two goods. -/
def mechanism : DirectMechanism Bool (Types (Fin 2)) (Fin 2 → Bool) :=
  agv (environment (Fin 2)) (prior (Fin 2)) efficientTrade

/-- Truthful reporting maximizes interim utility for every type vector in the closed square. -/
theorem isBICOn :
    IsBICOn (environment (Fin 2)) mechanism (prior (Fin 2))
      (independentBeliefs prior_independent) (fun _ ↦ Set.univ) :=
  isBICOn_agv _ _ _ prior_independent (QuasilinearEnvironment.isPrivateValues_ofPrivate _) _
    integrableOn (fun j ↦ integrable_welfareExcl j measurable_id) _ trade_maximizes

/-- Total signed transfers are zero at every report profile. -/
theorem sum_transfer_eq_zero (r : Profile (Types (Fin 2))) :
    ∑ i, mechanism.transfer i r = 0 :=
  isBudgetBalanced_agv (environment (Fin 2)) (prior (Fin 2)) efficientTrade r

private def allZero : Fin 2 → unitInterval := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩

private def allOne : Fin 2 → unitInterval := fun _ ↦ ⟨1, zero_le_one, le_rfl⟩

-- The all-zero true type cannot gain by reporting the opposite endpoints.
example (i : Bool) :
    interimUtility (environment (Fin 2)) mechanism (prior (Fin 2))
      (independentBeliefs prior_independent) i allZero allOne ≤
    interimUtility (environment (Fin 2)) mechanism (prior (Fin 2))
      (independentBeliefs prior_independent) i allZero allZero :=
  isBICOn.bic i allZero (Set.mem_univ _) allOne (Set.mem_univ _)

end MathEconLib.Examples.Mechanism.ExpectedExternalityIntervals
