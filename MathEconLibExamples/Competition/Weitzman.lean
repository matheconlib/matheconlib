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
the regulator does not. So `B'' = -b₂` and `C'' = c₂`. Payments for output at a price are
transfers between consumers and firms, so welfare is benefit minus resource cost, `B q - C q θ`.

* Under a **quantity** instrument, the regulator fixes `q` before `θ` is known.
* Under a **price** instrument, the regulator fixes `p` and firms then supply
  `supply p θ = (p - c₁ - θ) / c₂`, where marginal cost equals `p`. When `0 < c₂` this output
  maximizes profit `p q - C q θ` (`isMaxOn_supply`).

Expected welfare is `certainWelfare q` under the quantity `q` (`integral_welfare_quantity`) and
`certainWelfare ((p - c₁) / c₂) + σ² (c₂ - b₂) / (2 c₂²)` under the price `p`
(`integral_welfare_price`), where `σ²` is the variance of `θ` and `certainWelfare` is welfare at
`θ = 0`. So a price beats the quantity it induces without shock by `σ² (c₂ - b₂) / (2 c₂²)`
(`integral_welfare_price_sub_quantity`). Write `optimalQuantity = (b₁ - c₁) / (b₂ + c₂)` and
`optimalPrice` for the price at which firms supply it without shock; the identity
`expected_welfare_gap_eq` compares these two instruments and needs only `c₂ ≠ 0`.

Reading them as the *best* instruments needs more: `0 < c₂`, so that firms maximize profit, and
`0 < b₂ + c₂`, so that `optimalQuantity` and `optimalPrice` maximize expected welfare among
quantities and prices (`integral_welfare_quantity_le`, `integral_welfare_price_le`). Under these
assumptions and a nondegenerate shock, the best price beats every quantity exactly when costs are
more curved than benefits, `b₂ < c₂` (`weitzman`), and the best quantity beats every price exactly
when `c₂ < b₂` (`forall_integral_welfare_price_lt_iff`).

The worked instance `steepCost` takes a shock of `±1` with equal probabilities: the price is
better by `1 / 8`; with steeper benefits (`steepBenefit`) the ranking reverses, and
`balanced` gives a tie.

Output is not restricted to be nonnegative, and the benefit carries no shock: an additive benefit
shock independent of output does not change the comparison.

## References

M. L. Weitzman, « Prices vs. Quantities », *Rev. Econ. Stud.* **41**(4) (1974), 477–491,
§III, equation (20). Weitzman expands general benefit and cost functions to second order around
the optimum; with the globally quadratic `B` and `C` above, his approximation is exact, with
`B'' = -b₂`, `C'' = c₂` and no benefit shock. General `B` and `C` would need a separate
approximation theorem.
[DOI: 10.2307/2296698](https://doi.org/10.2307/2296698).
-/

namespace MathEconLibExamples.Competition.Weitzman

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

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

/-- The output where marginal benefit equals marginal cost without shock; it maximizes
`certainWelfare` when `0 < b₂ + c₂` (`certainWelfare_le`). -/
def optimalQuantity : ℝ := (M.b₁ - M.c₁) / (M.b₂ + M.c₂)

/-- The price at which firms supply `optimalQuantity` without shock; it maximizes expected
welfare among prices when `0 < b₂ + c₂` and `c₂ ≠ 0` (`integral_welfare_price_le`). -/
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
    M.welfare (M.supply p θ) θ = M.certainWelfare ((p - M.c₁) / M.c₂) +
      (M.b₂ * ((p - M.c₁) / M.c₂) - (M.b₁ - M.c₁)) / M.c₂ * θ +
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
private theorem integral_quadratic (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (α β γ : ℝ) :
    ∫ ω, (α + β * θ ω + γ * θ ω ^ 2) ∂μ = α + γ * variance θ μ := by
  have h1 : Integrable (fun ω ↦ β * θ ω) μ := (hθ.integrable one_le_two).const_mul β
  have h2 : Integrable (fun ω ↦ γ * θ ω ^ 2) μ := hθ.integrable_sq.const_mul γ
  have h0 : Integrable (fun ω ↦ α + β * θ ω) μ := (integrable_const α).add h1
  rw [integral_add h0 h2, integral_add (integrable_const α) h1, integral_const,
    integral_const_mul, integral_const_mul, hθ0,
    variance_of_integral_eq_zero hθ.aestronglyMeasurable.aemeasurable hθ0]
  simp

/-- Expected welfare of the quantity `q`. -/
theorem integral_welfare_quantity (hθ : Integrable θ μ) (hθ0 : μ[θ] = 0) (q : ℝ) :
    ∫ ω, M.welfare q (θ ω) ∂μ = M.certainWelfare q := by
  simp_rw [welfare_eq]
  rw [integral_sub (integrable_const _) (hθ.mul_const q), integral_mul_const, hθ0]
  simp

/-- Expected welfare of the price `p`: certain welfare at the output supplied without shock, plus
`σ² (c₂ - b₂) / (2 c₂²)`. -/
theorem integral_welfare_price (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0) (p : ℝ) :
    ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ =
      M.certainWelfare ((p - M.c₁) / M.c₂) + (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) * variance θ μ := by
  simp_rw [welfare_supply hc]
  exact integral_quadratic hθ hθ0 _ _ _

/-- `optimalQuantity` maximizes expected welfare among quantities. -/
theorem integral_welfare_quantity_le (hθ : Integrable θ μ) (hθ0 : μ[θ] = 0)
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

/-- A price beats the quantity it induces without shock by `σ² (c₂ - b₂) / (2 c₂²)`. -/
theorem integral_welfare_price_sub_quantity (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0)
    (p : ℝ) :
    ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ - ∫ ω, M.welfare ((p - M.c₁) / M.c₂) (θ ω) ∂μ =
      variance θ μ * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) := by
  rw [integral_welfare_price hθ hθ0 hc, integral_welfare_quantity (hθ.integrable one_le_two)]
  ring

/-- The expected welfare of `optimalPrice` exceeds that of `optimalQuantity` by
`σ² (B'' + C'') / (2 C''²)`, with `B'' = -b₂` and `C'' = c₂`. This identity needs only `c₂ ≠ 0`;
reading the two as the best instruments is `weitzman`. -/
theorem expected_welfare_gap_eq (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : M.c₂ ≠ 0) :
    ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ -
        ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ =
      variance θ μ * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) := by
  rw [← supply_optimalPrice_zero hc]
  exact integral_welfare_price_sub_quantity hθ hθ0 hc _

/-- With a nondegenerate shock, `optimalPrice` beats `optimalQuantity` exactly when costs are more
curved than benefits. -/
theorem integral_welfare_quantity_lt_iff (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : 0 < M.c₂)
    (hσ : 0 < variance θ μ) :
    ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ <
        ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ ↔ M.b₂ < M.c₂ := by
  rw [← sub_pos, expected_welfare_gap_eq hθ hθ0 hc.ne', mul_div_assoc, mul_pos_iff_of_pos_left hσ,
    div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- **Weitzman (1974).** With profit-maximizing firms (`0 < c₂`), a regulator whose expected
welfare has a maximum (`0 < b₂ + c₂`) and a nondegenerate shock, the best price beats every
quantity exactly when costs are more curved than benefits. -/
theorem weitzman (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0) (hc : 0 < M.c₂) (h : 0 < M.b₂ + M.c₂)
    (hσ : 0 < variance θ μ) :
    (∀ q, ∫ ω, M.welfare q (θ ω) ∂μ <
        ∫ ω, M.welfare (M.supply M.optimalPrice (θ ω)) (θ ω) ∂μ) ↔ M.b₂ < M.c₂ := by
  rw [← integral_welfare_quantity_lt_iff hθ hθ0 hc hσ]
  exact ⟨fun hq ↦ hq _, fun hq q ↦
    (integral_welfare_quantity_le (hθ.integrable one_le_two) hθ0 h q).trans_lt hq⟩

/-- Under the assumptions of `weitzman`, the best quantity beats every price exactly when
benefits are more curved than costs. -/
theorem forall_integral_welfare_price_lt_iff (hθ : MemLp θ 2 μ) (hθ0 : μ[θ] = 0)
    (hc : 0 < M.c₂) (h : 0 < M.b₂ + M.c₂) (hσ : 0 < variance θ μ) :
    (∀ p, ∫ ω, M.welfare (M.supply p (θ ω)) (θ ω) ∂μ <
        ∫ ω, M.welfare M.optimalQuantity (θ ω) ∂μ) ↔ M.c₂ < M.b₂ := by
  have key := expected_welfare_gap_eq hθ hθ0 hc.ne'
  have h2 : 0 < 2 * M.c₂ ^ 2 := by positivity
  refine ⟨fun hp ↦ ?_, fun hb p ↦ ?_⟩
  · by_contra! hb
    have : 0 ≤ variance θ μ * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) :=
      div_nonneg (mul_nonneg hσ.le (sub_nonneg.2 hb)) h2.le
    linarith [hp M.optimalPrice]
  · have : variance θ μ * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hσ (sub_neg.2 hb)) h2
    linarith [integral_welfare_price_le hθ hθ0 h hc.ne' p]

end Model

/-! ## A two-point shock -/

/-- Equal probabilities on `Bool`. -/
def fairCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩

theorem fairCoin_real_singleton (b : Bool) : fairCoin.real {b} = 1 / 2 := by
  cases b <;> simp [fairCoin, measureReal_def]

/-- The cost shock `±1` with equal probabilities. -/
def twoPointShock (b : Bool) : ℝ := if b then 1 else -1

theorem memLp_twoPointShock : MemLp twoPointShock 2 fairCoin := .of_discrete

theorem integral_twoPointShock : fairCoin[twoPointShock] = 0 := by
  rw [integral_fintype _ .of_finite]
  simp [fairCoin_real_singleton, twoPointShock]

theorem variance_twoPointShock : variance twoPointShock fairCoin = 1 := by
  rw [variance_of_integral_eq_zero Measurable.of_discrete.aemeasurable integral_twoPointShock,
    integral_fintype _ .of_finite]
  norm_num [fairCoin_real_singleton, twoPointShock]

/-- Costs more curved than benefits: `b₂ = 1 < 2 = c₂`. -/
def steepCost : Model := ⟨4, 1, 0, 2⟩

/-- Benefits more curved than costs: `b₂ = 3 > 2 = c₂`. -/
def steepBenefit : Model := ⟨4, 3, 0, 2⟩

/-- Equal curvatures: `b₂ = c₂ = 2`. -/
def balanced : Model := ⟨4, 2, 0, 2⟩

theorem steepCost_expected_welfare_gap :
    ∫ b, steepCost.welfare (steepCost.supply steepCost.optimalPrice (twoPointShock b))
        (twoPointShock b) ∂fairCoin -
      ∫ b, steepCost.welfare steepCost.optimalQuantity (twoPointShock b) ∂fairCoin = 1 / 8 := by
  rw [Model.expected_welfare_gap_eq memLp_twoPointShock integral_twoPointShock
    (by norm_num [steepCost]), variance_twoPointShock]
  norm_num [steepCost]

/-- With steep costs, the best price beats every quantity. -/
theorem steepCost_price_lt (q : ℝ) :
    ∫ b, steepCost.welfare q (twoPointShock b) ∂fairCoin <
      ∫ b, steepCost.welfare (steepCost.supply steepCost.optimalPrice (twoPointShock b))
        (twoPointShock b) ∂fairCoin :=
  (Model.weitzman memLp_twoPointShock integral_twoPointShock (by norm_num [steepCost])
    (by norm_num [steepCost]) (by norm_num [variance_twoPointShock])).2
    (by norm_num [steepCost]) q

/-- With steep benefits, the best quantity beats every price. -/
theorem steepBenefit_quantity_lt (p : ℝ) :
    ∫ b, steepBenefit.welfare (steepBenefit.supply p (twoPointShock b)) (twoPointShock b)
        ∂fairCoin <
      ∫ b, steepBenefit.welfare steepBenefit.optimalQuantity (twoPointShock b) ∂fairCoin :=
  (Model.forall_integral_welfare_price_lt_iff memLp_twoPointShock integral_twoPointShock
    (by norm_num [steepBenefit]) (by norm_num [steepBenefit])
    (by norm_num [variance_twoPointShock])).2 (by norm_num [steepBenefit]) p

/-- With equal curvatures, the best price and the best quantity tie. -/
theorem balanced_expected_welfare_gap :
    ∫ b, balanced.welfare (balanced.supply balanced.optimalPrice (twoPointShock b))
        (twoPointShock b) ∂fairCoin -
      ∫ b, balanced.welfare balanced.optimalQuantity (twoPointShock b) ∂fairCoin = 0 := by
  rw [Model.expected_welfare_gap_eq memLp_twoPointShock integral_twoPointShock
    (by norm_num [balanced])]
  simp [balanced]

end

end MathEconLibExamples.Competition.Weitzman
