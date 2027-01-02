/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shared budget with an outside investment opportunity

A target i has dollar requirement c i. Leaving v i uncovered costs η i times its square.
The planner spends c i − v i on the target and puts the residual z into a linear use
worth r per dollar. The budget is measured after mandatory payments. Values omit
constants independent of the allocation.

We apply the quadratic knapsack to *shortfalls*. Its half-multiplier μ gives the
supporting price 2μ of public funds. This price is at least r, with equality whenever
z is positive. The cross-budget bound prices finite changes without differentiability.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.TransitionBudget

open QuadraticKnapsack

variable {ι : Type*} [Fintype ι] {η c v : ι → ℝ} {B r μ z : ℝ}

/-- Spending on the targets, excluding the linear use. -/
def spend (c v : ι → ℝ) : ℝ := (∑ i, c i) - ∑ i, v i

/-- All attainable payoffs at a specified residual budget. -/
def values (η c : ι → ℝ) (r B : ℝ) : Set ℝ :=
  {w | ∃ (v : ι → ℝ) (z : ℝ), (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ c i) ∧ 0 ≤ z ∧
    spend c v + z = B ∧ r * z - cost η v = w}

/-- A price certificate fixes the shortfalls by clipping. The linear use absorbs
any residual and has to earn the public-funds price whenever funded. -/
def Clears (η c : ι → ℝ) (r B μ z : ℝ) : Prop :=
  r ≤ 2 * μ ∧ 0 ≤ z ∧ spend c (clipped η c μ) + z = B ∧ (2 * μ - r) * z = 0

/-- First price at the outside return. If that is unaffordable, raise the price
until the target expenditures alone exhaust the budget. -/
theorem exists_clearing (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i)
    (hr : 0 ≤ r) (hB : 0 ≤ B) : ∃ μ z, Clears η c r B μ z := by
  by_cases h : spend c (clipped η c (r / 2)) ≤ B
  · refine ⟨r / 2, B - spend c (clipped η c (r / 2)), by linarith,
      sub_nonneg.mpr h, by linarith, ?_⟩
    rw [show 2 * (r / 2) - r = 0 by ring, zero_mul]
  · unfold spend at h
    have hn := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ ↦ clipped_nonneg hη hc (show 0 ≤ r / 2 by linarith) i)
    obtain ⟨m, _, hm⟩ := exists_multiplier (X := (∑ i, c i) - B) hη hc
      (by linarith) (by linarith)
    refine ⟨m, 0, ?_, le_rfl, ?_, mul_zero _⟩
    · by_contra! hlt
      have hle : (∑ i, clipped η c m i) ≤ ∑ i, clipped η c (r / 2) i := by
        apply Finset.sum_le_sum
        intro i _
        exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (hη i).le)
      linarith
    · unfold spend
      linarith

omit [Fintype ι] in
/-- A target receives strictly positive funding exactly when its initial marginal
return exceeds the price. -/
theorem funded_iff (hη : ∀ i, 0 < η i) (c : ι → ℝ) (μ : ℝ) (i : ι) :
    0 < c i - clipped η c μ i ↔ 2 * μ < 2 * η i * c i := by
  rw [sub_pos, clipped_apply, min_lt_iff, div_lt_iff₀ (hη i)]
  simp only [lt_self_iff_false, false_or]
  constructor <;> intro h <;> linarith

omit [Fintype ι] in
/-- At the certified allocation, every funded target has marginal return equal to
the public price. Unfunded targets can be strictly below it. -/
theorem marginal_price (hη : ∀ i, 0 < η i) (c : ι → ℝ) (μ : ℝ) (i : ι) :
    2 * η i * clipped η c μ i ≤ 2 * μ ∧
    (0 < c i - clipped η c μ i → 2 * η i * clipped η c μ i = 2 * μ) := by
  have he : η i * (μ / η i) = μ := by
    rw [mul_div_assoc', mul_div_cancel_left₀ μ (hη i).ne']
  rw [clipped_apply]
  rcases le_total (c i) (μ / η i) with h | h
  · rw [min_eq_left h]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h (hη i).le]
    · intro hpos
      linarith
  · rw [min_eq_right h]
    constructor
    · linarith
    · intro _
      linarith

/-- A whole extra dollar, if the shortfall is at least one, has a curvature
correction. This compares two uses of that dollar holding all other entries fixed. -/
theorem dollar_iff (weight gap rate : ℝ) :
    rate ≤ weight * gap ^ 2 - weight * (gap - 1) ^ 2 ↔
      rate ≤ weight * (2 * gap - 1) := by
  rw [show weight * gap ^ 2 - weight * (gap - 1) ^ 2 = weight * (2 * gap - 1) by ring]

/-- Unlike the equal-total knapsack identity, this inequality permits arbitrary
changes of budget. The squared distance is retained as a loss bound. -/
theorem support_loss (hη : ∀ i, 0 < η i) (hv : ∀ i, v i ≤ c i) (μ : ℝ) :
    (∑ i, η i * (v i - clipped η c μ i) ^ 2) +
      2 * μ * (spend c (clipped η c μ) - spend c v) ≤
      cost η v - cost η (clipped η c μ) := by
  unfold spend cost
  rw [show (∑ i, c i) - (∑ i, clipped η c μ i) - ((∑ i, c i) - ∑ i, v i) =
    (∑ i, v i) - ∑ i, clipped η c μ i by ring,
    ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [clipped_apply]
  linarith only [multiplier_term_nonneg (μ := μ) (hη i) (hv i)]

/-- The clearing price supports the value function globally, even when the
comparison allocation uses a different budget or does not optimize. -/
theorem supporting_price (hη : ∀ i, 0 < η i) (h : Clears η c r B μ z)
    {B' w : ℝ} (hw : w ∈ values η c r B') :
    w ≤ r * z - cost η (clipped η c μ) + 2 * μ * (B' - B) := by
  obtain ⟨v, y, _, hv, hy, rfl, rfl⟩ := hw
  obtain ⟨hp, _, hB, hz⟩ := h
  have hn : 0 ≤ ∑ i, η i * (v i - clipped η c μ i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη i).le (sq_nonneg _)
  rw [← hB]
  linarith only [support_loss hη hv μ, hn, hz, mul_le_mul_of_nonneg_right hp hy]

/-- The certified plan attains the maximum. -/
theorem greatest (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r)
    (h : Clears η c r B μ z) :
    IsGreatest (values η c r B) (r * z - cost η (clipped η c μ)) := by
  refine ⟨⟨clipped η c μ, z, clipped_nonneg hη hc (by linarith [h.1]),
    clipped_le_cap η c μ, h.2.1, h.2.2.1, rfl⟩, ?_⟩
  intro w hw
  simpa only [sub_self, mul_zero, add_zero] using supporting_price hη h (B' := B) hw

/-- A finite fee displaces welfare between the two endpoint prices times the fee. -/
theorem fee_bounds (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r)
    {f ν y : ℝ} (h : Clears η c r B μ z) (h' : Clears η c r (B - f) ν y) :
    let loss := (r * z - cost η (clipped η c μ)) - (r * y - cost η (clipped η c ν))
    2 * μ * f ≤ loss ∧ loss ≤ 2 * ν * f := by
  dsimp only
  have hl := supporting_price hη h (greatest hη hc hr h').1
  have hu := supporting_price hη h' (greatest hη hc hr h).1
  constructor <;> linarith

end MathEconLib.Optimization.TransitionBudget
