/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
import MathEconLibExamples

/-! Regression checks of the prices-vs-quantities example, imported through the examples
umbrella. -/

open MeasureTheory ProbabilityTheory MathEconLibExamples.Competition.Weitzman

example (M : Model) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0) :
    ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ -
        ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ =
      variance θ μ * (-M.b₂ + M.c₂) / (2 * M.c₂ ^ 2) :=
  Model.weitzman hθ hθ0 hc

example (M : Model) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : 0 < M.c₂) (hσ : 0 < variance θ μ) :
    ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ <
        ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ ↔ M.b₂ < M.c₂ :=
  Model.integral_welfare_quantity_lt_iff hθ hθ0 hc hσ

example (M : Model) (hc : 0 < M.c₂) (p θ : ℝ) :
    IsMaxOn (fun q ↦ p * q - M.cost q θ) Set.univ (M.supply p θ) :=
  Model.isMaxOn_supply hc p θ

#print axioms Model.weitzman
