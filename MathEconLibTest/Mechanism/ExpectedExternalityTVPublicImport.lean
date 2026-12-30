/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-! # Public expected-externality deviation bounds -/

open MeasureTheory MathEconLib MathEconLib.Probability MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.GameTheory.BayesianPrior

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  (E : QuasilinearEnvironment I T O) (f : Profile T → O)
  (μ : Measure (Profile T)) [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ)
  (h : (i : I) → OpponentProfile T i → ℝ)
  (i : I) [Fintype (OpponentProfile T i)] (s r : T i)

example (hpriv : E.IsPrivateValues) {d : ℝ}
    (span : ∀ x y, externalityChange E f i s r x - externalityChange E f i s r y ≤ d) :
    interimUtility E (expectedGroves E μ f h) μ B i s r -
      interimUtility E (expectedGroves E μ f h) μ B i s s ≤
        (marginalOpponentDist μ i).tv (conditionalOpponentDist μ B i s) * d -
          (conditionalOpponentDist μ B i s).expect (welfareLoss E f i s r) :=
  interimUtility_sub_expectedGroves_le_tv_sub_welfareLoss E f μ B h hpriv i s r span

example (hpriv : E.IsPrivateValues) (hind : IsIndependentOfOpponents μ)
    {F : Set O} (hm : DirectMechanism.IsTotalValueMaximizingOn E (agv E μ f) F) {d : ℝ}
    (span : ∀ x y, externalityChange E f i s r x - externalityChange E f i s r y ≤ d) :
    interimUtility E (agv E μ f) μ (independentBeliefs hind) i s r ≤
      interimUtility E (agv E μ f) μ (independentBeliefs hind) i s s := by
  rw [agv_eq_expectedGroves] at hm ⊢
  have he : conditionalOpponentDist μ (independentBeliefs hind) i s = marginalOpponentDist μ i :=
    rfl
  apply sub_nonpos.mp
  simpa [he, FinDist.tv] using
    interimUtility_sub_expectedGroves_le_tv E f μ (independentBeliefs hind) _ hpriv hm i s r span

example : Mechanism.IsBudgetBalanced (agv E μ f) := isBudgetBalanced_agv E μ f
