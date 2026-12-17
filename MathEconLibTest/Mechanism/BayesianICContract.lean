/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism

/-!
# Conditional Bayesian incentive compatibility contracts

This pin fixes the mathematical content of the named characterization through the public
mechanism umbrella. An alias between two names for the same predicate cannot detect changes to
that predicate. This contract separately spells out finite conditional utilities, the deviation
direction, the true profile, and the true-type belief argument on both sides.
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.Mechanism MathEconLib.GameTheory
open MathEconLib.GameTheory.BayesianPrior

namespace MathEconLibTest.BayesianICContract

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
  [∀ i, MeasurableSpace (T i)]

example (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ)
    (D : ∀ i, Set (T i)) :
    DirectMechanism.Quasilinear.IsBICOn E M μ B D ↔
      (∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
        Integrable (fun θo ↦
          E.utility M i (insert i s θo) (Function.update (insert i s θo) i r))
          (B.opponents i s)) ∧
      (∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
        (∫ θo, E.utility M i (insert i s θo) (Function.update (insert i s θo) i r)
          ∂(B.opponents i s)) ≤
        ∫ θo, E.utility M i (insert i s θo) (Function.update (insert i s θo) i s)
          ∂(B.opponents i s)) :=
  DirectMechanism.Quasilinear.isBICOn_iff E M μ B D

-- Full-space recovery adds no conditional or global integrability hypotheses to legacy BIC.
example (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ) :
    DirectMechanism.Quasilinear.IsBIC E M μ B ↔
      (M.inducedBayesianGame E).IsPointwiseInterimBestResponse μ B
        (DirectMechanism.Quasilinear.truthfulStrategy E M) :=
  DirectMechanism.Quasilinear.isBIC_iff_isPointwiseInterimBestResponse E M μ B

example (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ) :
    DirectMechanism.Quasilinear.IsBIC E M μ B ↔
      M.IsBIC E.consequenceUtility μ B (fun _ ↦ ⟨id, measurable_id⟩) :=
  DirectMechanism.Quasilinear.isBIC_iff_mechanism_isBIC E M μ B

variable {A : I → Type*} [∀ i, MeasurableSpace (A i)]
  (M : MathEconLib.Mechanism I A O) (u : I → Profile T → (O × (I → ℝ)) → ℝ)
  (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ)
  (s : (M.toBayesianGame u).Strategy)

example : M.IsBIC u μ B s ↔
    (∀ i t a, Integrable ((M.toBayesianGame u).interimPayoffActionIntegrand i t a s)
      (B.opponents i t)) ∧
    (∀ i t a, (M.toBayesianGame u).interimPayoffAction μ B i t a s ≤
      (M.toBayesianGame u).interimPayoff μ B i t s) :=
  (M.toBayesianGame u).isPointwiseInterimBestResponse_iff μ B s

example
    (hex : M.IsExPostICWith (fun i θ c d ↦ u i θ c ≤ u i θ d) (fun i ↦ (s i).1))
    (hint : ∀ i t a, Integrable
      ((M.toBayesianGame u).interimPayoffActionIntegrand i t a s) (B.opponents i t)) :
    M.IsBIC u μ B s :=
  IsExPostICWith.isBIC M u μ B hex hint

example (h : M.IsBIC u μ B s)
    (hmeas : ∀ i, Measurable (fun p : Profile A × Profile T ↦
      (M.toBayesianGame u).payoff i p.1 p.2))
    (hint : (M.toBayesianGame u).IncumbentPayoffsIntegrable μ s) :
    (M.toBayesianGame u).IsBNE μ s :=
  IsBIC.isBNE M u μ B h hmeas hint

end MathEconLibTest.BayesianICContract
