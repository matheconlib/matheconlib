/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
-/
module

public import MathEconLib.ValueDistribution.UniformPricingGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A certified four-price grid for uniform values on `[0, 1]`

The buyer's value is uniform on `[0, 1]`, and the seller has continuation value and acquisition
cost `0`. On feasible prices the seller's profit is `p * (1 - p)`. The optimal price is `1/2`,
which earns `1/4`.

Suppose the seller may post only a price from the grid `{0, 1/3, 2/3, 1}`. Every price in
`[0, 1]` lies within `1/6` of a grid price. The two interior prices tie at `2/9`, so the grid
loses exactly `1/4 - 2/9 = 1/36`. The Lipschitz constant `uniformProfitLipschitzConst 0 1 0` is
`1`, so the general certificate bounds the loss by `1 * 1/6 = 1/6`. The stationary point `1/2`
lies in `[0, 1]`, so the quadratic certificate bounds the loss by `(1/6) ^ 2 / 1 = 1/36`, which
the grid attains.

## Clipped optimum

The quadratic certificate needs the stationary point to lie in `[0, 1]`. With continuation value
`-2` the stationary point is `(1 + -2) / 2 = -1/2`, below `[0, 1]`, so `uniformOptimalPrice`
clips the optimal price to `0`. Profit on feasible prices is `-2 + (p + 2) * (1 - p)`. Posting
`1/6` loses exactly `7/36`, which exceeds the would-be quadratic bound `(0 - 1/6) ^ 2 = 1/36`.
The grid `{1/6, 1/2, 5/6}` covers `[0, 1]` within `1/6` and its best quote is `1/6`. The certificate
with the linear term gives `(1/6) ^ 2 + 2 * |(-1/2) - 0| * (1/6) = 7/36`, attained by this grid.

## Main statements

* `isCover_grid`: the grid covers `[0, 1]` within `1/6`.
* `isMaxOn_profit_grid_oneThird`, `isMaxOn_profit_grid_twoThirds`: both interior grid prices
  maximize profit over the grid.
* `profit_optimal_sub_profit_grid`: the exact loss is `1/36`.
* `profit_optimal_sub_profit_grid_mem`: the certificate places the loss in `[0, 1/6]`.
* `profit_optimal_sub_profit_grid_mem_sq`: the quadratic certificate places the loss in
  `[0, 1/36]`.
* `profit_optimal_sub_profit_grid_eq_sq_bound`: the loss equals the quadratic bound.
* `uniformOptimalPrice_clipped`, `peak_not_mem_clipped`: with continuation value `-2`, the
  stationary point is infeasible and the optimal price is clipped to `0`.
* `clippedProfit_optimal_sub_clippedProfit_oneSixth`: posting `1/6` then loses exactly `7/36`.
* `sq_bound_lt_clippedProfit_optimal_sub_clippedProfit_oneSixth`: that loss exceeds the
  quadratic bound `1/36`.
* `clippedProfit_optimal_sub_profit_grid_mem`: the grid certificate with the linear term bounds
  the clipped loss by `7/36`.
-/

@[expose] public section

noncomputable section

namespace MathEconLibExamples.ValueDistribution.UniformPricingGrid

open MathEconLib MathEconLib.ValueDistribution Set SingleParameterProblem
open scoped NNReal

/-- Seller profit for uniform values on `[0, 1]` with zero continuation value and cost. -/
def profit (price : ℝ) : ℝ :=
  (uniformInterval 0 1 (zero_lt_one' ℝ)).sellerProfit (postedPriceProblem 0 1 price) 0 0

/-- The four quotes the seller may post. -/
def grid : Set ℝ := {0, 1/3, 2/3, 1}

theorem profit_eq {price : ℝ} (hprice : price ∈ Icc (0 : ℝ) 1) :
    profit price = price * (1 - price) := by
  rw [profit, sellerProfit_uniformInterval 0 1 (zero_lt_one' ℝ) price 0 0 hprice]
  ring

theorem grid_subset : grid ⊆ Icc (0 : ℝ) 1 := by
  rintro p (rfl | rfl | rfl | rfl) <;> constructor <;> norm_num

theorem grid_finite : grid.Finite := by
  simp [grid]

/-- Every feasible price is within `1/6` of a grid price. -/
theorem isCover_grid : Metric.IsCover (1/6 : ℝ≥0) (Icc (0 : ℝ) 1) grid := by
  refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun p hp ↦ ?_
  simp only [mem_iUnion, Metric.mem_closedBall, Real.dist_eq, exists_prop]
  have h6 : ((1/6 : ℝ≥0) : ℝ) = 1/6 := by norm_num
  rw [h6]
  obtain ⟨h0, h1⟩ := hp
  by_cases ha : p ≤ 1/6
  · exact ⟨0, by simp [grid], by rw [abs_le]; constructor <;> linarith⟩
  by_cases hb : p ≤ 1/2
  · exact ⟨1/3, by simp [grid], by rw [abs_le]; constructor <;> linarith⟩
  by_cases hc : p ≤ 5/6
  · exact ⟨2/3, by simp [grid], by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨1, by simp [grid], by rw [abs_le]; constructor <;> linarith⟩

theorem profit_oneThird : profit (1/3) = 2/9 := by
  rw [profit_eq ⟨by norm_num, by norm_num⟩]; norm_num

theorem profit_twoThirds : profit (2/3) = 2/9 := by
  rw [profit_eq ⟨by norm_num, by norm_num⟩]; norm_num

theorem uniformOptimalPrice_eq : uniformOptimalPrice 0 1 0 = 1/2 := by
  rw [uniformOptimalPrice_eq_peak 0 1 0 ⟨by norm_num, by norm_num⟩]; norm_num

private theorem isMaxOn_profit_grid_of_distance {price : ℝ} (hprice : price ∈ grid)
    (hdist : |(1/2 : ℝ) - price| = 1/6) : IsMaxOn profit grid price := by
  apply (isMaxOn_sellerProfit_uniformInterval_iff_isMinOn_abs_sub 0 1 (zero_lt_one' ℝ)
    0 0 grid_subset hprice).2
  intro q hq
  change |uniformOptimalPrice 0 1 0 - price| ≤ |uniformOptimalPrice 0 1 0 - q|
  rw [uniformOptimalPrice_eq, hdist]
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

theorem isMaxOn_profit_grid_oneThird : IsMaxOn profit grid (1/3) :=
  isMaxOn_profit_grid_of_distance (by simp [grid]) (by norm_num)

theorem isMaxOn_profit_grid_twoThirds : IsMaxOn profit grid (2/3) :=
  isMaxOn_profit_grid_of_distance (by simp [grid]) (by norm_num)

theorem profit_le_grid {p : ℝ} (hp : p ∈ grid) : profit p ≤ 2/9 :=
  (isMaxOn_profit_grid_oneThird hp).trans_eq profit_oneThird

/-- The continuous optimum earns `1/4`. -/
theorem profit_optimal : profit (uniformOptimalPrice 0 1 0) = 1/4 := by
  rw [uniformOptimalPrice_eq, profit_eq ⟨by norm_num, by norm_num⟩]; norm_num

/-- Posting either interior grid price loses exactly `1/36`. -/
theorem profit_optimal_sub_profit_grid :
    profit (uniformOptimalPrice 0 1 0) - profit (1/3) = 1/36 := by
  rw [profit_optimal, profit_oneThird]; norm_num

/-- The Lipschitz constant is `1` here. -/
theorem uniformProfitLipschitzConst_eq : uniformProfitLipschitzConst 0 1 0 = 1 := by
  apply NNReal.coe_injective
  rw [coe_uniformProfitLipschitzConst 0 1 0 (zero_lt_one' ℝ)]
  norm_num

/-- The general certificate bounds the loss by `1 * 1/6`. -/
theorem profit_optimal_sub_profit_grid_mem :
    profit (uniformOptimalPrice 0 1 0) - profit (1/3) ∈ Icc (0 : ℝ) (1/6) := by
  have h := sellerProfit_uniformOptimalPrice_sub_mem_of_isCover 0 1 (zero_lt_one' ℝ) 0 0
    isCover_grid grid_subset (by simp [grid]) isMaxOn_profit_grid_oneThird
  rw [uniformProfitLipschitzConst_eq] at h
  simpa [profit] using h

/-- The certificate is valid but not tight here: the exact loss `1/36` is well below `1/6`. -/
theorem profit_optimal_sub_profit_grid_lt :
    profit (uniformOptimalPrice 0 1 0) - profit (1/3) < 1/6 := by
  rw [profit_optimal_sub_profit_grid]; norm_num

/-- The stationary point `(1 + 0) / 2 = 1/2` lies in `[0, 1]`, so the quadratic certificate bounds
the loss by `(1/6) ^ 2 / (1 - 0) = 1/36`. -/
theorem profit_optimal_sub_profit_grid_mem_sq :
    profit (uniformOptimalPrice 0 1 0) - profit (1/3) ∈ Icc (0 : ℝ) (1/36) := by
  have h := sellerProfit_uniformOptimalPrice_sub_mem_sq_of_isCover 0 1 (zero_lt_one' ℝ) 0 0
    ⟨by norm_num, by norm_num⟩ isCover_grid grid_subset (by simp [grid])
    isMaxOn_profit_grid_oneThird
  norm_num at h
  simpa [profit] using h

/-- The quadratic certificate is tight here: the exact loss equals the bound `1/36`. -/
theorem profit_optimal_sub_profit_grid_eq_sq_bound :
    profit (uniformOptimalPrice 0 1 0) - profit (1/3) = ((1/6 : ℝ≥0) : ℝ) ^ 2 / (1 - 0) := by
  rw [profit_optimal_sub_profit_grid]; norm_num

/-! ### Clipped optimum -/

/-- Seller profit for uniform values on `[0, 1]` with continuation value `-2` and zero cost. -/
def clippedProfit (price : ℝ) : ℝ :=
  (uniformInterval 0 1 (zero_lt_one' ℝ)).sellerProfit (postedPriceProblem 0 1 price) (-2) 0

theorem clippedProfit_eq {price : ℝ} (hprice : price ∈ Icc (0 : ℝ) 1) :
    clippedProfit price = -2 + (price + 2) * (1 - price) := by
  rw [clippedProfit, sellerProfit_uniformInterval 0 1 (zero_lt_one' ℝ) price (-2) 0 hprice]
  ring

/-- The stationary point `(1 + -2) / 2 = -1/2` lies below the support. -/
theorem peak_not_mem_clipped : (1 + -2) / 2 ∉ Icc (0 : ℝ) 1 := fun h ↦ by
  norm_num at h

/-- The optimal price is clipped to the lower endpoint `0`. -/
theorem uniformOptimalPrice_clipped : uniformOptimalPrice 0 1 (-2) = 0 :=
  uniformOptimalPrice_eq_left 0 1 (-2) (by norm_num)

/-- Posting `1/6` loses exactly `7/36`. -/
theorem clippedProfit_optimal_sub_clippedProfit_oneSixth :
    clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) = 7/36 := by
  rw [uniformOptimalPrice_clipped, clippedProfit_eq ⟨le_rfl, zero_le_one⟩,
    clippedProfit_eq ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Without a feasible stationary point the quadratic bound fails: the loss `7/36` exceeds
`(0 - 1/6) ^ 2 / (1 - 0) = 1/36`. -/
theorem sq_bound_lt_clippedProfit_optimal_sub_clippedProfit_oneSixth :
    (uniformOptimalPrice 0 1 (-2) - 1/6) ^ 2 / (1 - 0) <
      clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) := by
  rw [clippedProfit_optimal_sub_clippedProfit_oneSixth, uniformOptimalPrice_clipped]
  norm_num

private def clippedGrid : Set ℝ := {1/6, 1/2, 5/6}

private theorem clippedGrid_subset : clippedGrid ⊆ Icc (0 : ℝ) 1 := by
  rintro p (rfl | rfl | rfl) <;> constructor <;> norm_num

private theorem isCover_clippedGrid : Metric.IsCover (1/6 : ℝ≥0) (Icc (0 : ℝ) 1) clippedGrid := by
  refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun p hp ↦ ?_
  simp only [mem_iUnion, Metric.mem_closedBall, Real.dist_eq, exists_prop]
  rw [show ((1/6 : ℝ≥0) : ℝ) = 1/6 by norm_num]
  obtain ⟨h0, h1⟩ := hp
  by_cases hlow : p ≤ 1/3
  · exact ⟨1/6, by simp [clippedGrid], by rw [abs_le]; constructor <;> linarith⟩
  by_cases hmid : p ≤ 2/3
  · exact ⟨1/2, by simp [clippedGrid], by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨5/6, by simp [clippedGrid], by rw [abs_le]; constructor <;> linarith⟩

private theorem isMaxOn_clippedProfit_grid : IsMaxOn clippedProfit clippedGrid (1/6) := by
  apply (isMaxOn_sellerProfit_uniformInterval_iff_isMinOn_abs_sub 0 1 (zero_lt_one' ℝ)
    (-2) 0 clippedGrid_subset (grid := 1/6) (by simp [clippedGrid])).2
  intro q hq
  change |uniformOptimalPrice 0 1 (-2) - 1/6| ≤ |uniformOptimalPrice 0 1 (-2) - q|
  rw [uniformOptimalPrice_clipped]
  rcases hq with rfl | rfl | rfl <;> norm_num

/-- With the optimum clipped to `0`, the best of `1/6`, `1/2`, and `5/6` loses at most `7/36`
by the grid certificate with the linear term. The exact loss is `7/36`. -/
theorem clippedProfit_optimal_sub_profit_grid_mem :
    clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) ∈ Icc (0 : ℝ) (7/36) := by
  have h := sellerProfit_uniformOptimalPrice_sub_mem_sq_add_mul_of_isCover 0 1 (zero_lt_one' ℝ)
    (-2) 0 isCover_clippedGrid clippedGrid_subset (by simp [clippedGrid]) isMaxOn_clippedProfit_grid
  norm_num [uniformOptimalPrice_clipped] at h ⊢
  exact h

end MathEconLibExamples.ValueDistribution.UniformPricingGrid
