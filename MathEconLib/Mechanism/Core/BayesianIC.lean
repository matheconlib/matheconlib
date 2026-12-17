/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.Bayesian
public import MathEconLib.Mechanism.Core.BayesianUtility
public import MathEconLib.Mechanism.Core.DeterministicIC
public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.Interim

/-!
# Bayesian incentive compatibility with conditional beliefs

Bayesian incentive compatibility compares prescribed play with unilateral actions under the
player's true-type conditional beliefs. A mechanism and supplied real-valued consequence
utilities determine the game. Quasilinear direct mechanisms specialize prescribed play to
truthful reporting and utility to outcome value plus the signed transfer received.

`IsBICOn` is pointwise on declared type/report sets relative to a selected conditional-belief
version. At marginally null types this is additional belief data, not information determined by
the prior. Changing only those null-type beliefs can change pointwise BIC without changing the
prior. Conditional utilities must be integrable; totalized integrals cannot certify BIC.
On the full type spaces, pointwise BIC implies truthful Bayesian Nash equilibrium when the
realized truthful payoffs are integrable and the game payoffs are jointly measurable.

## References

Roger B. Myerson (1985), *Bayesian equilibrium and incentive-compatibility: an introduction*,
§§1 and 5. <https://home.uchicago.edu/~rmyerson/research/myerson1985pazner.pdf>

Matthew O. Jackson (2003), *Mechanism Theory*, §§4.1–4.7.
<https://web.stanford.edu/~jacksonm/mechtheo.pdf>
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.GameTheory
open MathEconLib.GameTheory.BayesianPrior

namespace MathEconLib.Mechanism

variable {I : Type*} {T A : I → Type*} {O : Type*} [DecidableEq I]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
  (M : Mechanism I A O) (u : I → Profile T → (O × (I → ℝ)) → ℝ)
  (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ)

/-- Prescribed play maximizes finite conditional expected utility against every own action
at each own type under the selected beliefs. -/
abbrev IsBIC (s : (M.toBayesianGame u).Strategy) : Prop :=
  (M.toBayesianGame u).IsPointwiseInterimBestResponse μ B s

/-- Ex-post incentive compatibility for the supplied utility implies pointwise Bayesian
incentive compatibility when every conditional action payoff is integrable. -/
theorem IsExPostICWith.isBIC {s : (M.toBayesianGame u).Strategy}
    (h : M.IsExPostICWith (fun i θ c d ↦ u i θ c ≤ u i θ d) (fun i ↦ (s i).1))
    (hint : ∀ i t a, Integrable
      ((M.toBayesianGame u).interimPayoffActionIntegrand i t a s) (B.opponents i t)) :
    M.IsBIC u μ B s := by
  refine BayesianGame.IsPointwiseInterimBestResponse.of_ae_payoff_le (M.toBayesianGame u)
    μ B s hint fun i t a ↦ Filter.Eventually.of_forall fun θo ↦ ?_
  rw [← (M.toBayesianGame u).payoff_insert_eq_interimPayoffActionIntegrand
    i t s s (fun _ _ ↦ rfl) θo]
  exact (M.isExPostICWith_iff _ _).mp h (insert i t θo) i a

/-- Pointwise BIC gives Bayesian Nash equilibrium among integrable unilateral deviations
when realized payoffs are jointly measurable and incumbent payoffs are globally integrable. -/
theorem IsBIC.isBNE {s : (M.toBayesianGame u).Strategy} (h : M.IsBIC u μ B s)
    (hmeas : ∀ i, Measurable (fun p : Profile A × Profile T ↦
      (M.toBayesianGame u).payoff i p.1 p.2))
    (hint : (M.toBayesianGame u).IncumbentPayoffsIntegrable μ s) :
    (M.toBayesianGame u).IsBNE μ s :=
  BayesianGame.IsPointwiseInterimBestResponse.isBNE (M.toBayesianGame u) μ B hmeas h hint

end MathEconLib.Mechanism

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  [∀ i, MeasurableSpace (T i)]
  (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
  (μ : Measure (Profile T)) (B : ConditionalBeliefs μ)

/-- The measurable strategy in which each agent reports its own true type. -/
def truthfulStrategy : (M.inducedBayesianGame E).Strategy := fun _ ↦ ⟨id, measurable_id⟩

/-- Conditional expected quasilinear utility from report `r` at true type `s`, with truthful
opponents. -/
def interimUtility (i : I) (s r : T i) : ℝ :=
  (M.inducedBayesianGame E).interimPayoffAction μ B i s r (truthfulStrategy E M)

/-- The report-deviation integrand keeps true types fixed when the report changes. -/
lemma interimUtility_eq_integral (i : I) (s r : T i) :
    interimUtility E M μ B i s r =
      ∫ θo, E.utility M i (insert i s θo) (Function.update (insert i s θo) i r)
        ∂(B.opponents i s) := rfl

/-- Pointwise quasilinear Bayesian IC on the declared sets of true types and reports, relative to
selected conditional beliefs. Every permitted report has integrable conditional utility.
Independence and private values are not required. -/
structure IsBICOn [IsProbabilityMeasure μ] (D : ∀ i, Set (T i)) : Prop where
  /-- All conditional utility comparisons are between finite expectations. -/
  integrable : ∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
    Integrable (fun θo ↦
      E.utility M i (insert i s θo) (Function.update (insert i s θo) i r))
      (B.opponents i s)
  /-- Truthful reporting weakly maximizes expected utility at the same true-type beliefs. -/
  bic : ∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
    interimUtility E M μ B i s r ≤ interimUtility E M μ B i s s

/-- Quasilinear BIC is exactly conditional integrability and truthful optimality, with true types
and their conditional beliefs fixed while the report changes. -/
theorem isBICOn_iff [IsProbabilityMeasure μ] (D : ∀ i, Set (T i)) :
    IsBICOn E M μ B D ↔
      (∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
        Integrable (fun θo ↦
          E.utility M i (insert i s θo) (Function.update (insert i s θo) i r))
          (B.opponents i s)) ∧
      (∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
        (∫ θo, E.utility M i (insert i s θo) (Function.update (insert i s θo) i r)
          ∂(B.opponents i s)) ≤
        ∫ θo, E.utility M i (insert i s θo) (Function.update (insert i s θo) i s)
          ∂(B.opponents i s)) :=
  ⟨fun h ↦ ⟨h.integrable, h.bic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Pointwise quasilinear BIC on the full type spaces, relative to the selected conditional-belief
version. -/
abbrev IsBIC [IsProbabilityMeasure μ] : Prop := IsBICOn E M μ B (fun _ ↦ Set.univ)

/-- Full-space quasilinear BIC is exactly guarded pointwise interim best response at the truthful
strategy. No additional integrability assumption is required. This does not identify arbitrary
set-restricted `IsBICOn` with full-space optimality. -/
theorem isBIC_iff_isPointwiseInterimBestResponse [IsProbabilityMeasure μ] :
    IsBIC E M μ B ↔ (M.inducedBayesianGame E).IsPointwiseInterimBestResponse μ B
      (truthfulStrategy E M) :=
  ⟨fun h ↦ ⟨fun i s r ↦ h.integrable i s (Set.mem_univ _) r (Set.mem_univ _),
    fun i s r ↦ h.bic i s (Set.mem_univ _) r (Set.mem_univ _)⟩,
    fun h ↦ ⟨fun i s _ r _ ↦ h.integrable i s r, fun i s _ r _ ↦ h.bestResponse i s r⟩⟩

/-- With quasilinear utility and the truthful strategy, generic BIC is exactly full-space
quasilinear BIC. -/
theorem isBIC_iff_mechanism_isBIC [IsProbabilityMeasure μ] :
    IsBIC E M μ B ↔ M.IsBIC E.consequenceUtility μ B
      (fun _ ↦ ⟨id, measurable_id⟩) :=
  isBIC_iff_isPointwiseInterimBestResponse E M μ B

/-- Full-space pointwise quasilinear BIC implies that truth is a Bayesian Nash equilibrium. This
implication does not identify pointwise beliefs at null types with the weaker a.e. equilibrium
condition. -/
theorem IsBIC.isBNE [IsProbabilityMeasure μ] (h : IsBIC E M μ B)
    (hmeas : ∀ i, Measurable (fun p : Profile T × Profile T ↦
      (M.inducedBayesianGame E).payoff i p.1 p.2))
    (hint : (M.inducedBayesianGame E).IncumbentPayoffsIntegrable μ (truthfulStrategy E M)) :
    (M.inducedBayesianGame E).IsBNE μ (truthfulStrategy E M) :=
  Mechanism.IsBIC.isBNE M E.consequenceUtility μ B
    ((isBIC_iff_mechanism_isBIC E M μ B).mp h) hmeas hint

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
