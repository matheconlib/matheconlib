/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Pricing.ValueDistribution.UniformPricingGrid
import MathEconLibExamples.Pricing.ValueDistribution.UniformPricingGrid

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

end UniformPricingGridExample
