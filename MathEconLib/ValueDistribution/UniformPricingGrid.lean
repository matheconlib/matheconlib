/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.CoverMax
public import MathEconLib.ValueDistribution.UniformPricing

import Mathlib.Tactic.Linarith

/-!
# Certified posted pricing on a finite grid

A seller who can post only prices from a grid `G ⊆ [a, b]` loses some profit relative to the
optimal uniform posted price `uniformOptimalPrice a b r`. If `G` covers `[a, b]` within `δ`, this
file bounds that loss by `L * δ`, where `L` is a Lipschitz constant of the seller's profit on
`[a, b]`. Both the loss and the bound are in seller-profit units.

On feasible prices, the profit difference factors as
`(p - q) * (b + r - p - q) / (b - a)`. Since `p + q` lies in `[2 * a, 2 * b]`, the middle factor
lies between `r - b` and `b + r - 2 * a`, so the profit is Lipschitz on `[a, b]` with constant
`max |b + r - 2 * a| |b - r| / (b - a)`. Both ends of that range are approached in the limit: for
prices `a` and `a + ε`, or `b - ε` and `b`, the secant slope tends to the corresponding endpoint
slope as `ε` tends to `0`. These limits are why no smaller constant of this form holds; this file
does not prove that sharpness claim.

The comparison with an arbitrary feasible price is `Metric.IsCover.le_add_mul_of_isMaxOn`. Here
the feasible maximizer is the existing `uniformOptimalPrice`.

When the unconstrained stationary point `(b + r) / 2` is itself feasible, the optimal price is that
stationary point and the loss at a feasible price `q` is exactly `(p* - q) ^ 2 / (b - a)`. The loss
of a grid maximizer is then at most `δ ^ 2 / (b - a)`, which is second order in `δ`. This includes
the boundary cases `(b + r) / 2 = a` and `(b + r) / 2 = b`, where the optimum is an endpoint at
which the profit's slope from within `[a, b]` vanishes. When the stationary price `m = (b + r) / 2`
lies outside `[a, b]`, the optimum is a clipped endpoint with nonzero slope from within `[a, b]`.
The grid certificate for arbitrary `r` bounds the loss by
`(δ ^ 2 + 2 * |m - p*| * δ) / (b - a)`, where `p* = uniformOptimalPrice a b r`.

## Main definitions

* `uniformProfitLipschitzConst a b r`: the Lipschitz constant
  `max |b + r - 2 * a| |b - r| / (b - a)`.

## Main statements

* `lipschitzOnWith_sellerProfit_uniformInterval`: the seller's profit is Lipschitz on `[a, b]`.
* `isMaxOn_sellerProfit_uniformInterval_iff_isMinOn_abs_sub`: the best quotes in any feasible
  grid are those closest to the optimal uniform price.
* `sellerProfit_uniformInterval_le_add_of_isCover`: if `g` maximizes profit over the grid, the
  profit at every feasible price is at most the profit at `g` plus `L * δ`.
* `sellerProfit_uniformOptimalPrice_sub_mem_of_isCover`: the loss relative to the optimal price
  lies in `[0, L * δ]`.
* `exists_isMaxOn_sellerProfit_uniformInterval_of_isCover`: a finite nonempty grid has a maximizer
  with this certificate.
* `sellerProfit_uniformOptimalPrice_sub_mem_sq_add_mul_of_isCover`: the bound with a linear term
  proportional to the distance from the stationary price to the feasible interval.
* `sellerProfit_uniformOptimalPrice_sub_eq_sq`: if `(b + r) / 2 ∈ [a, b]`, the loss at a feasible
  price `q` is `(p* - q) ^ 2 / (b - a)`.
* `sellerProfit_uniformOptimalPrice_sub_mem_sq_of_isCover`: if `(b + r) / 2 ∈ [a, b]`, the loss of
  a grid maximizer lies in `[0, δ ^ 2 / (b - a)]`.
-/

namespace MathEconLib

@[expose] public section

noncomputable section

open Set SingleParameterProblem
open scoped NNReal

namespace ValueDistribution

/-- The Lipschitz constant of uniform seller profit on `[a, b]`:
`max |b + r - 2 * a| |b - r| / (b - a)`, truncated at `0` so that it is a `ℝ≥0`. When `a < b`
it is never truncated (`coe_uniformProfitLipschitzConst`). -/
def uniformProfitLipschitzConst (a b continuationValue : ℝ) : ℝ≥0 :=
  (max |b + continuationValue - 2 * a| |b - continuationValue| / (b - a)).toNNReal

theorem coe_uniformProfitLipschitzConst (a b continuationValue : ℝ) (hab : a < b) :
    (uniformProfitLipschitzConst a b continuationValue : ℝ) =
      max |b + continuationValue - 2 * a| |b - continuationValue| / (b - a) :=
  Real.coe_toNNReal _ (div_nonneg ((abs_nonneg _).trans (le_max_right _ _))
    (sub_nonneg.mpr hab.le))

/-- On feasible prices, the seller's profit is Lipschitz with constant
`uniformProfitLipschitzConst a b r`. -/
theorem lipschitzOnWith_sellerProfit_uniformInterval (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) :
    LipschitzOnWith (uniformProfitLipschitzConst a b continuationValue)
      (fun price ↦
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost)
      (Icc a b) := by
  refine LipschitzOnWith.of_dist_le' fun p hp q hq ↦ ?_
  have hden : 0 < b - a := sub_pos.mpr hab
  have hmid : |b + continuationValue - p - q| ≤
      max |b + continuationValue - 2 * a| |b - continuationValue| := by
    rw [max_comm, ← abs_neg (b - continuationValue)]
    exact abs_le_max_abs_abs (by linarith [hp.2, hq.2]) (by linarith [hp.1, hq.1])
  rw [Real.dist_eq, Real.dist_eq,
    sellerProfit_uniformInterval_sub a b hab continuationValue acquisitionCost hp hq,
    abs_div, abs_mul, abs_of_pos hden, div_mul_eq_mul_div, mul_comm _ |p - q|]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmid (abs_nonneg _)) hden.le

/-- A quote in a feasible grid maximizes uniform posted-price profit exactly when it is closest
to the optimal uniform price. This includes ties and optima clipped to a support endpoint. -/
theorem isMaxOn_sellerProfit_uniformInterval_iff_isMinOn_abs_sub (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) {G : Set ℝ} (hGS : G ⊆ Icc a b) {grid : ℝ}
    (hgridG : grid ∈ G) :
    IsMaxOn (fun price ↦ (uniformInterval a b hab).sellerProfit (postedPriceProblem a b price)
      continuationValue acquisitionCost) G grid ↔
    IsMinOn (fun price ↦ |uniformOptimalPrice a b continuationValue - price|) G grid := by
  let p := uniformOptimalPrice a b continuationValue
  let m := (b + continuationValue) / 2
  let profit (price : ℝ) :=
    (uniformInterval a b hab).sellerProfit (postedPriceProblem a b price)
      continuationValue acquisitionCost
  let loss (d : ℝ) := (d ^ 2 + 2 * |m - p| * d) / (b - a)
  have hloss : StrictMonoOn loss (Ici 0) := by
    intro d hd e he hde
    exact div_lt_div_of_pos_right
      (add_lt_add_of_lt_of_le ((sq_lt_sq₀ hd he).2 hde)
        (mul_le_mul_of_nonneg_left hde.le (by positivity))) (sub_pos.mpr hab)
  have loss_eq {price : ℝ} (hprice : price ∈ Icc a b) : profit p - profit price = loss |p - price| :=
    sellerProfit_uniformOptimalPrice_sub_eq_sq_add_mul a b hab continuationValue acquisitionCost
      hprice
  change (∀ price ∈ G, profit price ≤ profit grid) ↔ ∀ price ∈ G, |p - grid| ≤ |p - price|
  refine forall₂_congr fun price hprice ↦ ?_
  calc
    profit price ≤ profit grid ↔ profit p - profit grid ≤ profit p - profit price :=
      (sub_le_sub_iff_left _).symm
    _ ↔ loss |p - grid| ≤ loss |p - price| := by
      rw [loss_eq (hGS hgridG), loss_eq (hGS hprice)]
    _ ↔ |p - grid| ≤ |p - price| := hloss.le_iff_le (abs_nonneg _) (abs_nonneg _)

/-- If `grid` maximizes the seller's profit over a grid `G ⊆ [a, b]` that covers `[a, b]` within
`δ`, then the profit at every feasible price is at most the profit at `grid` plus `L * δ`. -/
theorem sellerProfit_uniformInterval_le_add_of_isCover (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) {δ : ℝ≥0} {G : Set ℝ}
    (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) {grid : ℝ}
    (hgrid : IsMaxOn
      (fun price ↦
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost) G grid)
    {price : ℝ} (hprice : price ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit
        (postedPriceProblem a b price) continuationValue acquisitionCost ≤
      (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b grid) continuationValue acquisitionCost +
        uniformProfitLipschitzConst a b continuationValue * δ :=
  hG.le_add_mul_of_isMaxOn hGS
    (lipschitzOnWith_sellerProfit_uniformInterval a b hab continuationValue acquisitionCost)
    hgrid hprice

/-- The profit lost by posting a grid maximizer instead of the optimal uniform price lies in
`[0, L * δ]` when the grid lies in `[a, b]` and covers it within `δ`. -/
theorem sellerProfit_uniformOptimalPrice_sub_mem_of_isCover (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) {δ : ℝ≥0} {G : Set ℝ}
    (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) {grid : ℝ} (hgridG : grid ∈ G)
    (hgrid : IsMaxOn
      (fun price ↦
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost) G grid) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b continuationValue))
          continuationValue acquisitionCost -
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b grid) continuationValue acquisitionCost ∈
      Icc 0 (uniformProfitLipschitzConst a b continuationValue * δ : ℝ) :=
  hG.sub_le_mul_of_isMaxOn hGS
    (lipschitzOnWith_sellerProfit_uniformInterval a b hab continuationValue acquisitionCost)
    hgrid hgridG (uniformOptimalPrice_mem_Icc a b continuationValue hab)
    (isMaxOn_sellerProfit_uniformInterval a b hab continuationValue acquisitionCost)

/-- A finite grid `G ⊆ [a, b]` that covers `[a, b]` within `δ` has a profit maximizer, and
posting it loses at most `L * δ` relative to the optimal uniform price. The grid is nonempty
because it covers the nonempty interval `[a, b]`. -/
theorem exists_isMaxOn_sellerProfit_uniformInterval_of_isCover (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) {δ : ℝ≥0} {G : Set ℝ}
    (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) (hfin : G.Finite) :
    ∃ grid ∈ G,
      IsMaxOn
        (fun price ↦
          (uniformInterval a b hab).sellerProfit
            (postedPriceProblem a b price) continuationValue acquisitionCost) G grid ∧
      (uniformInterval a b hab).sellerProfit
            (postedPriceProblem a b (uniformOptimalPrice a b continuationValue))
            continuationValue acquisitionCost -
          (uniformInterval a b hab).sellerProfit
            (postedPriceProblem a b grid) continuationValue acquisitionCost ∈
        Icc 0 (uniformProfitLipschitzConst a b continuationValue * δ : ℝ) := by
  obtain ⟨grid, hgridG, hgrid, -⟩ :=
    hG.exists_isMaxOn_le_add_mul hGS hfin (hG.nonempty (nonempty_Icc.mpr hab.le))
    (lipschitzOnWith_sellerProfit_uniformInterval a b hab continuationValue acquisitionCost)
  exact ⟨grid, hgridG, hgrid, sellerProfit_uniformOptimalPrice_sub_mem_of_isCover a b hab
    continuationValue acquisitionCost hG hGS hgridG hgrid⟩

/-- On a feasible `δ`-cover, a grid maximizer loses at most
`(δ ^ 2 + 2 * |m - p*| * δ) / (b - a)` relative to the optimal price `p*`, where `m = (b + r) / 2`
is the unconstrained stationary price. The loss is nonnegative. -/
theorem sellerProfit_uniformOptimalPrice_sub_mem_sq_add_mul_of_isCover (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) {δ : ℝ≥0} {G : Set ℝ}
    (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) {grid : ℝ} (hgridG : grid ∈ G)
    (hgrid : IsMaxOn
      (fun price ↦
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost) G grid) :
    let m := (b + continuationValue) / 2
    let p := uniformOptimalPrice a b continuationValue
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b p) continuationValue acquisitionCost -
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b grid) continuationValue acquisitionCost ∈
      Icc 0 (((δ : ℝ) ^ 2 + 2 * |m - p| * δ) / (b - a)) := by
  let profit : ℝ → ℝ := fun price ↦
    (uniformInterval a b hab).sellerProfit
      (postedPriceProblem a b price) continuationValue acquisitionCost
  let m := (b + continuationValue) / 2
  let p := uniformOptimalPrice a b continuationValue
  change profit p - profit grid ∈ Icc 0 (((δ : ℝ) ^ 2 + 2 * |m - p| * δ) / (b - a))
  have hp : p ∈ Icc a b := uniformOptimalPrice_mem_Icc a b continuationValue hab
  obtain ⟨q, hqG, hq⟩ : ∃ q ∈ G, dist p q ≤ δ := by
    simpa using hG.subset_iUnion_closedBall hp
  rw [Real.dist_eq] at hq
  refine ⟨sub_nonneg.mpr (isMaxOn_sellerProfit_uniformInterval a b hab
    continuationValue acquisitionCost (hGS hgridG)), ?_⟩
  have hcoef : 0 ≤ 2 * |m - p| := by positivity
  calc
    _ ≤ profit p - profit q := sub_le_sub_left (hgrid hqG) _
    _ = (|p - q| ^ 2 + 2 * |m - p| * |p - q|) / (b - a) :=
      sellerProfit_uniformOptimalPrice_sub_eq_sq_add_mul a b hab continuationValue acquisitionCost
        (hGS hqG)
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hq 2)
        (mul_le_mul_of_nonneg_left hq hcoef)) (sub_pos.mpr hab).le

/-- If the unconstrained stationary point `(b + r) / 2` is feasible, the profit lost by posting a
feasible price `q` instead of the optimal price `p*` is exactly `(p* - q) ^ 2 / (b - a)`. The
hypothesis allows `(b + r) / 2` to be an endpoint of `[a, b]`; it excludes a clipped optimum, at
which the loss is first order in `p* - q`. -/
theorem sellerProfit_uniformOptimalPrice_sub_eq_sq (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) (hpeak : (b + continuationValue) / 2 ∈ Icc a b)
    {price : ℝ} (hprice : price ∈ Icc a b) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b continuationValue))
          continuationValue acquisitionCost -
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost =
      (uniformOptimalPrice a b continuationValue - price) ^ 2 / (b - a) := by
  have hopt := uniformOptimalPrice_eq_peak a b continuationValue hpeak
  simpa only [← hopt, sub_self, abs_zero, mul_zero, zero_mul, add_zero, sq_abs] using
    sellerProfit_uniformOptimalPrice_sub_eq_sq_add_mul a b hab continuationValue acquisitionCost
      hprice

/-- If the unconstrained stationary point `(b + r) / 2` is feasible and `grid` maximizes the
seller's profit over a grid `G ⊆ [a, b]` that covers `[a, b]` within `δ`, the profit lost by
posting `grid` instead of the optimal price lies in `[0, δ ^ 2 / (b - a)]`. -/
theorem sellerProfit_uniformOptimalPrice_sub_mem_sq_of_isCover (a b : ℝ) (hab : a < b)
    (continuationValue acquisitionCost : ℝ) (hpeak : (b + continuationValue) / 2 ∈ Icc a b)
    {δ : ℝ≥0} {G : Set ℝ} (hG : Metric.IsCover δ (Icc a b) G) (hGS : G ⊆ Icc a b) {grid : ℝ}
    (hgridG : grid ∈ G)
    (hgrid : IsMaxOn
      (fun price ↦
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b price) continuationValue acquisitionCost) G grid) :
    (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b (uniformOptimalPrice a b continuationValue))
          continuationValue acquisitionCost -
        (uniformInterval a b hab).sellerProfit
          (postedPriceProblem a b grid) continuationValue acquisitionCost ∈
      Icc 0 ((δ : ℝ) ^ 2 / (b - a)) := by
  have hopt := uniformOptimalPrice_eq_peak a b continuationValue hpeak
  simpa only [← hopt, sub_self, abs_zero, mul_zero, zero_mul, add_zero] using
    sellerProfit_uniformOptimalPrice_sub_mem_sq_add_mul_of_isCover a b hab continuationValue
      acquisitionCost hG hGS hgridG hgrid

end ValueDistribution

end

end

end MathEconLib
