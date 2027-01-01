/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import MathEconLib.Pricing.ValueDistribution.PostedPrice
public import MathEconLib.Pricing.ValueDistribution.PriceLevels.LogSurplus

/-!
# Price-level guarantees for the posted-price problem

`postedRevenue` is the seller's profit in `postedPriceProblem` when the buyer's value distribution
is the law of a random variable on a finite probability space, with no continuation value and no
acquisition cost. This states the geometric-mean guarantee in those terms.

## Main statements

* `sellerProfit_postedPriceProblem_eq_postedRevenue`: the two notions of revenue agree.
* `exists_sellerProfit_ge_geometric_mean`: with at most `n` positive values, some realized value is
  a price whose profit is at least `exp (-1 + 1 / n)` times the geometric mean of the value.
-/

@[expose] public section

open Finset MeasureTheory Real
open MathEconLib.Probability MathEconLib.SingleParameterProblem

namespace MathEconLib.PriceLevels

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The value distribution of `v` under a finite distribution of types. -/
noncomputable def finValueDistribution (d : FinDist α) (v : α → ℝ) : ValueDistribution :=
  ValueDistribution.ofRandomVariable ⟨d.toMeasure, inferInstance⟩ v
    (measurable_of_finite v).aemeasurable

theorem probAtLeast_finValueDistribution (d : FinDist α) (v : α → ℝ) (p : ℝ) :
    (finValueDistribution d v).probAtLeast p = ∑ a with p ≤ v a, d.pmf a := by
  classical
  have hmeas : MeasurableSet {a | p ≤ v a} := Set.Finite.measurableSet (Set.toFinite _)
  have hreal : (finValueDistribution d v).probAtLeast p =
      ((finValueDistribution d v : ValueDistribution) : Measure ℝ).real (Set.Ici p) :=
    (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
  have hmap : ((finValueDistribution d v : ValueDistribution) : Measure ℝ) =
      Measure.map v d.toMeasure :=
    ValueDistribution.toMeasure_ofRandomVariable _ _ _
  rw [hreal, hmap, map_measureReal_apply (measurable_of_finite v) measurableSet_Ici]
  change d.toMeasure.real {a | p ≤ v a} = _
  rw [d.toMeasure_real_apply hmeas]
  rfl

/-- Seller profit from the posted price `p` is `postedRevenue`. -/
theorem sellerProfit_postedPriceProblem_eq_postedRevenue (d : FinDist α) (v : α → ℝ)
    (lowestType highestType p : ℝ) :
    (finValueDistribution d v).sellerProfit
      (postedPriceProblem lowestType highestType p) 0 0 = postedRevenue d v p := by
  rw [ValueDistribution.sellerProfit_postedPriceProblem_zero, probAtLeast_finValueDistribution,
    postedRevenue]

/-- **Price guarantee against the geometric mean, for seller profit.** With at most `n` positive
values, posting one of them earns at least `exp (-1 + 1 / n)` times the geometric mean of the
value. -/
theorem exists_sellerProfit_ge_geometric_mean (d : FinDist α) (v : α → ℝ)
    (lowestType highestType : ℝ) (hv : ∀ a ∈ d.support, 0 < v a) {n : ℕ} (hn : 0 < n)
    (hcard : #(d.support.image v) ≤ n) :
    ∃ a ∈ d.support,
      exp (-1 + 1 / n) * exp (∫ a, log (v a) ∂d.toMeasure) ≤
        (finValueDistribution d v).sellerProfit
          (postedPriceProblem lowestType highestType (v a)) 0 0 := by
  obtain ⟨a, ha, h⟩ := exists_price_ge_exp_neg_one_add_inv d v hv hn hcard
  refine ⟨a, ha, ?_⟩
  rwa [sellerProfit_postedPriceProblem_eq_postedRevenue, ← FinDist.expect_eq_integral]

end MathEconLib.PriceLevels
