/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.RepurchaseMarket
import Mathlib.Tactic.Ring

/-!
# Conditional sales inversion in the repurchase model

The offset includes the new product's type-specific utility and continuation.
The scale for each type averages the inverse logit denominator across holdings.
Given those scales, one scalar logarithm per product recovers its common utility.
At a solution, the inclusive values in the scales must agree with the product
scores. Holding the scales fixed does not prove uniqueness of that joint system.

This is the within-date calculation in
[Mustafa's repurchase example](https://github.com/matheconlib/matheconlib/pull/957).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

namespace Repurchase

variable {T H J : Type*} [Fintype T] [Fintype H] [Fintype J]

/-- Average inverse denominator conditional on a taste type. -/
def scale (w : FinDist H) (x : ℝ) (k : H → ℝ) : ℝ :=
  ∑ h, w h / (Real.exp x + Real.exp (k h))

private theorem positive_average {X : Type*} [Fintype X] (w : FinDist X) (f : X → ℝ)
    (hf : ∀ x, 0 < f x) : 0 < ∑ x, w x * f x := by
  obtain ⟨x, hx⟩ := w.exists_pmf_pos
  exact Finset.sum_pos' (fun i _ => mul_nonneg (w.nonneg i) (hf i).le)
    ⟨x, Finset.mem_univ x, mul_pos hx (hf x)⟩

theorem scale_pos (w : FinDist H) (x : ℝ) (k : H → ℝ) : 0 < scale w x k := by
  simp only [scale, div_eq_mul_inv]
  exact positive_average w _ fun h => inv_pos.mpr (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- The mixture of actual product probabilities equals the fixed-denominator
sales equation at the consistent inclusive value. -/
theorem sales_scale (w : FinDist H) (k : H → ℝ) (b : J → ℝ) (j : J) :
    Demand.shares w (fun h => logitLaw (indices (k h) b)) (some j) =
      scale w (logSum b) k * Real.exp (b j) := by
  have : Nonempty J := ⟨j⟩
  change (∑ h, w h * (Real.exp (b j) / ∑ a, Real.exp (indices (k h) b a))) = _
  rw [scale, Finset.sum_mul, logSum, Real.exp_log (den_pos b)]
  apply Finset.sum_congr rfl
  intro h _
  rw [denominator, add_comm (Real.exp (k h))]
  simp only [div_eq_mul_inv]
  ac_rfl

variable (types : FinDist T) (hold : T → FinDist H) (keep : T → H → ℝ)
    (offset : T → J → ℝ)

/-- Positive coefficient of the exponential of a product's common utility. -/
def coefficient (x : T → ℝ) (j : J) : ℝ :=
  ∑ t, types t * (scale (hold t) (x t) (keep t) * Real.exp (offset t j))

omit [Fintype J] in
theorem coefficient_pos (x : T → ℝ) (j : J) :
    0 < coefficient types hold keep offset x j :=
  positive_average types _ fun _ => mul_pos (scale_pos _ _ _) (Real.exp_pos _)

/-- Sales at the quote, mixing actual choices over holdings and taste types. -/
def mixedSales (δ : J → ℝ) (j : J) : ℝ :=
  ∑ t, types t * Demand.shares (hold t)
    (fun h => logitLaw (indices (keep t h) (fun l => δ l + offset t l))) (some j)

theorem mixedSales_eq (δ : J → ℝ) (x : T → ℝ)
    (hx : ∀ t, x t = logSum (fun l => δ l + offset t l)) (j : J) :
    mixedSales types hold keep offset δ j =
      Real.exp (δ j) * coefficient types hold keep offset x j := by
  rw [mixedSales, coefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [sales_scale, hx, Real.exp_add]
  ring

/-- Conditional inversion for positive sales, with the consistency hypothesis
on the purchase indices kept explicit. -/
theorem mixedSales_iff (δ : J → ℝ) (x : T → ℝ)
    (hx : ∀ t, x t = logSum (fun l => δ l + offset t l))
    (j : J) {s : ℝ} (hs : 0 < s) :
    mixedSales types hold keep offset δ j = s ↔
      δ j = Real.log s - Real.log (coefficient types hold keep offset x j) := by
  have hc := coefficient_pos types hold keep offset x j
  rw [mixedSales_eq types hold keep offset δ x hx, ← Real.log_div hs.ne' hc.ne',
    ← eq_div_iff hc.ne']
  exact ⟨fun h => by rw [← h, Real.log_exp],
    fun h => by rw [h, Real.exp_log (div_pos hs hc)]⟩

end Repurchase

end MathEconLib.Examples.Econometrics.DynamicChoice
