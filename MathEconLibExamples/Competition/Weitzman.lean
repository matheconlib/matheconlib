/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Prices vs. quantities (Weitzman, 1974)

A regulator controls the output `q` of an activity with benefit `B q = b₁ q - b₂ q² / 2` and cost
`C q θ = (c₁ + θ) q + c₂ q² / 2`, where `θ` is a cost shock with mean zero that firms observe and
the regulator does not. So `B'' = -b₂` and `C'' = c₂`, and welfare is `B q - C q θ`.

* Under a **quantity** instrument, the regulator fixes `q` before `θ` is known.
* Under a **price** instrument, the regulator fixes `p` and firms then choose `q` to maximize
  `p q - C q θ`, that is, `supply p θ = (p - c₁ - θ) / c₂`, where marginal cost equals `p`
  (`isMaxOn_supply`).

Expected welfare is `certainWelfare q` under the quantity `q` (`integral_welfare_quantity`) and
`certainWelfare ((p - c₁) / c₂) + σ² (c₂ - b₂) / (2 c₂²)` under the price `p`
(`integral_welfare_price`), where `σ²` is the variance of `θ` and `certainWelfare` is welfare at
`θ = 0`. The best quantity is `optimalQuantity = (b₁ - c₁) / (b₂ + c₂)` and the best price is
`optimalPrice`, the marginal cost of that quantity at `θ = 0`. Weitzman's theorem (`weitzman`)
says that the expected welfare of the best price exceeds that of the best quantity by
`σ² (B'' + C'') / (2 C''²)`, so prices are better exactly when costs are more curved than
benefits, `b₂ < c₂` (`integral_welfare_quantity_lt_iff`).

Output is not restricted to be nonnegative, as in Weitzman's quadratic approximation, and the
benefit carries no shock: an additive benefit shock independent of output does not change the
comparison.

## References

M. L. Weitzman, « Prices vs. Quantities », *Rev. Econ. Stud.* **41**(4) (1974), 477–491,
equation (11) with `B'' = -b₂`, `C'' = c₂` and no benefit shock.
[DOI: 10.2307/2296698](https://doi.org/10.2307/2296698).
-/

namespace MathEconLibExamples.Competition.Weitzman

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

/-- Linear–quadratic primitives: marginal benefit `b₁ - b₂ q` and marginal cost `c₁ + θ + c₂ q`
under the cost shock `θ`. -/
structure Model where
  /-- Marginal benefit at zero output. -/
  b₁ : ℝ
  /-- Slope of the decreasing marginal benefit, `-B''`. -/
  b₂ : ℝ
  /-- Marginal cost at zero output and zero shock. -/
  c₁ : ℝ
  /-- Slope of the marginal cost, `C''`. -/
  c₂ : ℝ

namespace Model

variable (M : Model)

/-- Benefit of output `q`. -/
def benefit (q : ℝ) : ℝ := M.b₁ * q - M.b₂ / 2 * q ^ 2

/-- Cost of output `q` under the cost shock `θ`. -/
def cost (q θ : ℝ) : ℝ := (M.c₁ + θ) * q + M.c₂ / 2 * q ^ 2

/-- Welfare of output `q` under the cost shock `θ`. -/
def welfare (q θ : ℝ) : ℝ := M.benefit q - M.cost q θ

/-- Welfare of output `q` without shock. -/
def certainWelfare (q : ℝ) : ℝ := (M.b₁ - M.c₁) * q - (M.b₂ + M.c₂) / 2 * q ^ 2

/-- Output of firms facing the price `p` under the cost shock `θ`: marginal cost equals `p`. -/
def supply (p θ : ℝ) : ℝ := (p - M.c₁ - θ) / M.c₂

/-- The output maximizing `certainWelfare`, where marginal benefit equals marginal cost. -/
def optimalQuantity : ℝ := (M.b₁ - M.c₁) / (M.b₂ + M.c₂)

/-- The price at which firms supply `optimalQuantity` without shock. -/
def optimalPrice : ℝ := M.c₁ + M.c₂ * M.optimalQuantity

variable {M}

/-- With increasing marginal cost, `supply p θ` maximizes profit at the price `p`. -/
theorem isMaxOn_supply (hc : 0 < M.c₂) (p θ : ℝ) :
    IsMaxOn (fun q ↦ p * q - M.cost q θ) univ (M.supply p θ) := by
  refine isMaxOn_iff.2 fun q _ ↦ ?_
  have hs : M.c₂ * M.supply p θ = p - M.c₁ - θ := mul_div_cancel₀ _ hc.ne'
  have key : p * M.supply p θ - M.cost (M.supply p θ) θ - (p * q - M.cost q θ) =
      M.c₂ / 2 * (q - M.supply p θ) ^ 2 := by
    unfold cost
    linear_combination (q - M.supply p θ) * hs
  linarith [mul_nonneg (half_pos hc).le (sq_nonneg (q - M.supply p θ))]

/-- With concave certain welfare, `optimalQuantity` maximizes it. -/
theorem certainWelfare_le (h : 0 < M.b₂ + M.c₂) (q : ℝ) :
    M.certainWelfare q ≤ M.certainWelfare M.optimalQuantity := by
  have hq : (M.b₂ + M.c₂) * M.optimalQuantity = M.b₁ - M.c₁ := mul_div_cancel₀ _ h.ne'
  have key : M.certainWelfare M.optimalQuantity - M.certainWelfare q =
      (M.b₂ + M.c₂) / 2 * (q - M.optimalQuantity) ^ 2 := by
    unfold certainWelfare
    linear_combination (q - M.optimalQuantity) * hq
  linarith [mul_nonneg (half_pos h).le (sq_nonneg (q - M.optimalQuantity))]

theorem welfare_eq (q θ : ℝ) : M.welfare q θ = M.certainWelfare q - θ * q := by
  unfold welfare benefit cost certainWelfare
  ring

theorem welfare_supply (hc : M.c₂ ≠ 0) (p θ : ℝ) :
    M.welfare (M.supply p θ) θ = M.certainWelfare ((p - M.c₁) / M.c₂) -
      ((M.b₁ - M.c₁ - (M.b₂ + M.c₂) * ((p - M.c₁) / M.c₂)) / M.c₂ + (p - M.c₁) / M.c₂) * θ +
      (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) * θ ^ 2 := by
  unfold welfare benefit cost certainWelfare supply
  field_simp
  ring

theorem supply_optimalPrice_zero (hc : M.c₂ ≠ 0) :
    (M.optimalPrice - M.c₁) / M.c₂ = M.optimalQuantity := by
  rw [optimalPrice, add_sub_cancel_left, mul_div_cancel_left₀ _ hc]

/-! ## Expected welfare -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}

/-- The expectation of a quadratic in a shock with mean zero. -/
theorem integral_quadratic (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (α β γ : ℝ) :
    ∫ ω, (α + β * θ ω + γ * θ ω ^ 2) ∂μ = α + γ * variance θ μ := by
  have h1 : Integrable (fun ω ↦ β * θ ω) μ := (hθ.integrable one_le_two).const_mul β
  have h2 : Integrable (fun ω ↦ γ * θ ω ^ 2) μ := hθ.integrable_sq.const_mul γ
  have h0 : Integrable (fun ω ↦ α + β * θ ω) μ := (integrable_const α).add h1
  rw [integral_add h0 h2, integral_add (integrable_const α) h1, integral_const,
    integral_const_mul, integral_const_mul, hθ0,
    variance_of_integral_eq_zero hθ.aestronglyMeasurable.aemeasurable hθ0]
  simp

/-- Expected welfare of the quantity `q`. -/
theorem integral_welfare_quantity (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (q : ℝ) :
    ∫ ω, M.welfare q (θ ω) ∂μ = M.certainWelfare q := by
  have := integral_quadratic hθ hθ0 (M.certainWelfare q) (-q) 0
  simp only [zero_mul, add_zero] at this
  rw [← this]
  congr 1 with ω
  rw [welfare_eq]
  ring

/-- Expected welfare of the price `p`: certain welfare at the output supplied without shock, plus
`σ² (c₂ - b₂) / (2 c₂²)`. -/
theorem integral_welfare_price (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0) (p : ℝ) :
    ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ =
      M.certainWelfare ((p - M.c₁) / M.c₂) + (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) * variance θ μ := by
  rw [← integral_quadratic hθ hθ0 _
    (-((M.b₁ - M.c₁ - (M.b₂ + M.c₂) * ((p - M.c₁) / M.c₂)) / M.c₂ + (p - M.c₁) / M.c₂))]
  congr 1 with ω
  rw [welfare_supply hc]
  ring

/-- `optimalQuantity` maximizes expected welfare among quantities. -/
theorem integral_welfare_quantity_le (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0)
    (h : 0 < M.b₂ + M.c₂) (q : ℝ) :
    ∫ ω, M.welfare q (θ ω) ∂μ ≤ ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ := by
  rw [integral_welfare_quantity hθ hθ0, integral_welfare_quantity hθ hθ0]
  exact certainWelfare_le h q

/-- `optimalPrice` maximizes expected welfare among prices. -/
theorem integral_welfare_price_le (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0)
    (h : 0 < M.b₂ + M.c₂) (hc : M.c₂ ≠ 0) (p : ℝ) :
    ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ ≤
      ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ := by
  rw [integral_welfare_price hθ hθ0 hc, integral_welfare_price hθ hθ0 hc,
    supply_optimalPrice_zero hc]
  linarith [certainWelfare_le h ((p - M.c₁) / M.c₂)]

/-- **Weitzman (1974).** The expected welfare of the best price exceeds that of the best quantity
by `σ² (B'' + C'') / (2 C''²)`, with `B'' = -b₂` and `C'' = c₂`. -/
theorem weitzman (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0) :
    ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ -
        ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ =
      variance θ μ * (-M.b₂ + M.c₂) / (2 * M.c₂ ^ 2) := by
  rw [integral_welfare_price hθ hθ0 hc, integral_welfare_quantity hθ hθ0,
    supply_optimalPrice_zero hc]
  ring

/-- With a nondegenerate shock, the best price beats the best quantity exactly when costs are
more curved than benefits. -/
theorem integral_welfare_quantity_lt_iff (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : 0 < M.c₂)
    (hσ : 0 < variance θ μ) :
    ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ <
        ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ ↔ M.b₂ < M.c₂ := by
  rw [← sub_pos, weitzman hθ hθ0 hc.ne', mul_div_assoc, mul_pos_iff_of_pos_left hσ,
    div_pos_iff_of_pos_right (mul_pos two_pos (pow_pos hc 2))]
  constructor <;> intro h <;> linarith

end Model

end

end MathEconLibExamples.Competition.Weitzman
