/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
-/
module

import MathEconLib.ValueDistribution.UniformPricingGrid
import MathEconLibExamples.ValueDistribution.UniformPricingGrid

/-!
# Certified uniform grid pricing: API checks

These checks pin the uniform grid certificate and the numbers of the `[0, 1]` example.
-/

noncomputable section

open MathEconLib MathEconLib.ValueDistribution Set SingleParameterProblem
open scoped NNReal

namespace UniformPricingGridCompatibility

variable (a b : ℝ) (hab : a < b) (r c : ℝ)

/-- The constant is the stated expression whenever `a < b`. -/
example : (uniformProfitLipschitzConst a b r : ℝ) = max |b + r - 2 * a| |b - r| / (b - a) :=
  coe_uniformProfitLipschitzConst a b r hab

/-- The profit is Lipschitz on feasible prices, for any acquisition cost. -/
example : LipschitzOnWith (uniformProfitLipschitzConst a b r)
    (fun p ↦ (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) (Icc a b) :=
  lipschitzOnWith_sellerProfit_uniformInterval a b hab r c

/-- The loss certificate against `uniformOptimalPrice`, in seller-profit units. -/
example {δ : ℝ≥0} {G : Set ℝ} (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b)
    {g : ℝ} (hgG : g ∈ G)
    (hg : IsMaxOn (fun p ↦
      (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) G g) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b r)) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b g) r c ∈
      Icc 0 (uniformProfitLipschitzConst a b r * δ : ℝ) :=
  sellerProfit_uniformOptimalPrice_sub_mem_of_isCover a b hab r c hG hGS hgG hg

/-- Existence needs finiteness but no separate nonemptiness hypothesis: the cover of the
nonempty interval `[a, b]` supplies it. -/
example {δ : ℝ≥0} {G : Set ℝ} (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b)
    (hfin : G.Finite) :
    ∃ g ∈ G,
      IsMaxOn (fun p ↦
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) G g ∧
      (uniformInterval a b hab).sellerProfit
            (postedPriceProblem a b (uniformOptimalPrice a b r)) r c -
          (uniformInterval a b hab).sellerProfit (postedPriceProblem a b g) r c ∈
        Icc 0 (uniformProfitLipschitzConst a b r * δ : ℝ) :=
  exists_isMaxOn_sellerProfit_uniformInterval_of_isCover a b hab r c hG hGS hfin

example {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b q) r c =
      (p - q) * (b + r - p - q) / (b - a) :=
  sellerProfit_uniformInterval_sub a b hab r c hp hq

example {q : ℝ} (hq : q ∈ Icc a b) :
    let m := (b + r) / 2
    let p := uniformOptimalPrice a b r
    (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b q) r c =
      (|p - q| ^ 2 + 2 * |m - p| * |p - q|) / (b - a) :=
  sellerProfit_uniformOptimalPrice_sub_eq_sq_add_mul a b hab r c hq

/-- On a feasible grid, profit maximizers are exactly the nearest quotes. -/
example {G : Set ℝ} (hGS : G ⊆ Icc a b) {g : ℝ} (hg : g ∈ G) :
    IsMaxOn (fun p ↦ (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) G g ↔
      IsMinOn (fun p ↦ |uniformOptimalPrice a b r - p|) G g :=
  isMaxOn_sellerProfit_uniformInterval_iff_isMinOn_abs_sub a b hab r c hGS hg

example {δ : ℝ≥0} {G : Set ℝ} (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b)
    {g : ℝ} (hgG : g ∈ G)
    (hg : IsMaxOn (fun p ↦
      (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) G g) :
    let m := (b + r) / 2
    let p := uniformOptimalPrice a b r
    (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b g) r c ∈
      Icc 0 (((δ : ℝ) ^ 2 + 2 * |m - p| * δ) / (b - a)) :=
  sellerProfit_uniformOptimalPrice_sub_mem_sq_add_mul_of_isCover a b hab r c hG hGS hgG hg

/-- With a feasible stationary point, the loss at a feasible price is quadratic. -/
example (hpeak : (b + r) / 2 ∈ Icc a b) {q : ℝ} (hq : q ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b r)) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b q) r c =
      (uniformOptimalPrice a b r - q) ^ 2 / (b - a) :=
  sellerProfit_uniformOptimalPrice_sub_eq_sq a b hab r c hpeak hq

/-- The stationary point may be an endpoint: `r = 2 * a - b` puts it at `a`. -/
example {q : ℝ} (hq : q ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b (2 * a - b))) (2 * a - b) c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b q) (2 * a - b) c =
      (a - q) ^ 2 / (b - a) := by
  have hpeak : (b + (2 * a - b)) / 2 ∈ Icc a b := by
    rw [show (b + (2 * a - b)) / 2 = a by ring]
    exact left_mem_Icc.mpr hab.le
  have hopt : uniformOptimalPrice a b (2 * a - b) = a := by
    rw [uniformOptimalPrice_eq_peak a b _ hpeak]
    ring
  simpa only [hopt] using sellerProfit_uniformOptimalPrice_sub_eq_sq a b hab (2 * a - b) c hpeak hq

/-- The stationary point is the upper endpoint when `r = b`. -/
example {q : ℝ} (hq : q ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b b)) b c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b q) b c =
      (b - q) ^ 2 / (b - a) := by
  have heq : (b + b) / 2 = b := by ring
  have hpeak : (b + b) / 2 ∈ Icc a b := by
    rw [heq]
    exact right_mem_Icc.mpr hab.le
  have hopt := (uniformOptimalPrice_eq_peak a b b hpeak).trans heq
  simpa only [hopt] using sellerProfit_uniformOptimalPrice_sub_eq_sq a b hab b c hpeak hq

/-- With a feasible stationary point, a grid maximizer loses at most `δ ^ 2 / (b - a)`. -/
example (hpeak : (b + r) / 2 ∈ Icc a b) {δ : ℝ≥0} {G : Set ℝ}
    (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) {g : ℝ} (hgG : g ∈ G)
    (hg : IsMaxOn (fun p ↦
      (uniformInterval a b hab).sellerProfit (postedPriceProblem a b p) r c) G g) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b r)) r c -
        (uniformInterval a b hab).sellerProfit (postedPriceProblem a b g) r c ∈
      Icc 0 ((δ : ℝ) ^ 2 / (b - a)) :=
  sellerProfit_uniformOptimalPrice_sub_mem_sq_of_isCover a b hab r c hpeak hG hGS hgG hg

end UniformPricingGridCompatibility

namespace UniformPricingGridExample

open MathEconLibExamples.ValueDistribution.UniformPricingGrid

example : Metric.IsCover (1/6 : ℝ≥0) (Icc (0 : ℝ) 1) grid := isCover_grid
example : profit (uniformOptimalPrice 0 1 0) = 1/4 := profit_optimal
example : profit (1/3) = 2/9 ∧ profit (2/3) = 2/9 := ⟨profit_oneThird, profit_twoThirds⟩
example : profit (uniformOptimalPrice 0 1 0) - profit (1/3) = 1/36 :=
  profit_optimal_sub_profit_grid
example : uniformProfitLipschitzConst 0 1 0 = 1 := uniformProfitLipschitzConst_eq
example : profit (uniformOptimalPrice 0 1 0) - profit (1/3) ∈ Icc (0 : ℝ) (1/6) :=
  profit_optimal_sub_profit_grid_mem
example : profit (uniformOptimalPrice 0 1 0) - profit (1/3) ∈ Icc (0 : ℝ) (1/36) :=
  profit_optimal_sub_profit_grid_mem_sq
example : profit (uniformOptimalPrice 0 1 0) - profit (1/3) = ((1/6 : ℝ≥0) : ℝ) ^ 2 / (1 - 0) :=
  profit_optimal_sub_profit_grid_eq_sq_bound

/-! The clipped case: the stationary point `-1/2` is infeasible, and the quadratic bound fails. -/

example (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : clippedProfit p = -2 + (p + 2) * (1 - p) :=
  clippedProfit_eq hp
example : (1 + -2) / 2 ∉ Icc (0 : ℝ) 1 := peak_not_mem_clipped
example : uniformOptimalPrice 0 1 (-2) = 0 := uniformOptimalPrice_clipped
example : clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) = 7/36 :=
  clippedProfit_optimal_sub_clippedProfit_oneSixth
example : (uniformOptimalPrice 0 1 (-2) - 1/6) ^ 2 / (1 - 0) <
    clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) :=
  sq_bound_lt_clippedProfit_optimal_sub_clippedProfit_oneSixth
example : clippedProfit (uniformOptimalPrice 0 1 (-2)) - clippedProfit (1/6) ∈ Icc (0 : ℝ) (7/36) :=
  clippedProfit_optimal_sub_profit_grid_mem

end UniformPricingGridExample
