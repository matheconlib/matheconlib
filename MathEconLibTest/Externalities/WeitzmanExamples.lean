/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the prices-vs-quantities example, imported through the examples
umbrella: the full signatures of firm supply, the two regulator optima, the welfare-gap identity
and Weitzman's ranking, and the two-point shock instance. -/

public section

namespace MathEconLibTest.Externalities.WeitzmanExamples

open MeasureTheory ProbabilityTheory MathEconLibExamples.Externalities.Weitzman

theorem isMaxOn_supply_pin (M : Model) (hc : 0 < M.c₂) (p θ : ℝ) :
    IsMaxOn (fun q ↦ p * q - M.cost q θ) Set.univ (M.supply p θ) :=
  Model.isMaxOn_supply hc p θ

theorem integral_welfare_quantity_le_pin (M : Model) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ} (hθ : Integrable θ μ) (hθ0 : μ[θ] = 0)
    (h : 0 < M.b₂ + M.c₂) (q : ℝ) :
    ∫ ω, M.welfare q (θ ω) ∂μ ≤ ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ :=
  Model.integral_welfare_quantity_le hθ hθ0 h q

theorem integral_welfare_price_le_pin (M : Model) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0)
    (h : 0 < M.b₂ + M.c₂) (hc : M.c₂ ≠ 0) (p : ℝ) :
    ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ ≤
      ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ :=
  Model.integral_welfare_price_le hθ hθ0 h hc p

theorem expected_welfare_gap_eq_pin (M : Model) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0)
    (hc : M.c₂ ≠ 0) :
    ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ -
        ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ =
      variance θ μ * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) :=
  Model.expected_welfare_gap_eq hθ hθ0 hc

theorem weitzman_pin (M : Model) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : Ω → ℝ} (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : 0 < M.c₂)
    (h : 0 < M.b₂ + M.c₂) (hσ : 0 < variance θ μ) :
    (∀ q, ∫ ω, M.welfare q (θ ω) ∂μ <
        ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ) ↔ M.b₂ < M.c₂ :=
  Model.weitzman hθ hθ0 hc h hσ

theorem steepCost_pin :
    ∫ b, steepCost.welfare (steepCost.supply steepCost.optimalPrice (twoPointShock b))
        (twoPointShock b) ∂fairCoin -
      ∫ b, steepCost.welfare steepCost.optimalQuantity (twoPointShock b) ∂fairCoin = 1 / 8 :=
  steepCost_expected_welfare_gap

theorem steepBenefit_pin (p : ℝ) :
    ∫ b, steepBenefit.welfare (steepBenefit.supply p (twoPointShock b)) (twoPointShock b)
        ∂fairCoin <
      ∫ b, steepBenefit.welfare steepBenefit.optimalQuantity (twoPointShock b) ∂fairCoin :=
  steepBenefit_quantity_lt p

theorem balanced_pin :
    ∫ b, balanced.welfare (balanced.supply balanced.optimalPrice (twoPointShock b))
        (twoPointShock b) ∂fairCoin -
      ∫ b, balanced.welfare balanced.optimalQuantity (twoPointShock b) ∂fairCoin = 0 :=
  balanced_expected_welfare_gap

#print axioms Model.weitzman
#print axioms steepCost_expected_welfare_gap

end MathEconLibTest.Externalities.WeitzmanExamples

end
