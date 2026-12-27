/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MergerMarket
import Mathlib.Tactic

/-!
# Private and joint incentives to lower prices

Below the welfare threshold, each private gain exceeds the largest joint gain.
These bounds retain the same demand evaluator and marginal costs.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

/-- Largest joint profit gain from lowering one price. -/
def jointGap (h : ℝ) : ℝ := h * (1 - 2*h) / ((2+3*h)*(1+h))

private theorem earnings_eq {h : ℝ} (hh : 0 < h) (i : Bool) (s : Bool → Bool) :
    (industry h).earnings (fun _ _ ↦ 1) i s =
    ((if s i then 4 else 3) - 1) * (if s i then h/2 else h) /
      (1 + ((if s true then h/2 else h) + (if s false then h/2 else h))) := by
  rw [Market.earnings_eq]
  simp only [Fintype.sum_unique, Market.quantity_eq, Fintype.sum_prod_type,
    Fintype.sum_bool, show (default : Unit) = () by rfl, attraction_eq hh]
  change ((if s i then 4 else 3) - 1) *
    (1 * (1 * (if s i then h/2 else h) / _)) = _
  ring

/-- Closed form for a firm's unilateral low-price gain at either rival price. -/
theorem private_gain_eq {h : ℝ} (hh : 0 < h) (i : Bool) (s : Bool → Bool) :
    (industry h).earnings (fun _ _ ↦ 1) i (Function.update s i false) -
      (industry h).earnings (fun _ _ ↦ 1) i (Function.update s i true) =
    if s (!i) then h*(2-h)/(2*(2+3*h)*(1+h)) else h/((1+2*h)*(2+3*h)) := by
  rw [earnings_eq hh, earnings_eq hh]
  have h₁ : 1 + h ≠ 0 := by positivity
  have h₂ : 1 + 2*h ≠ 0 := by positivity
  have h₃ : 2 + 3*h ≠ 0 := by positivity
  cases i <;> cases h₀ : s false <;> cases h₄ : s true <;>
    simp [Function.update, h₀, h₄] <;> field_simp <;> ring

/-- Closed form for the joint low-price gain at either rival price. -/
theorem joint_gain_eq {h : ℝ} (hh : 0 < h) (i : Bool) (s : Bool → Bool) :
    profit h (Function.update s i false) - profit h (Function.update s i true) =
    if s (!i) then jointGap h else h*(1-2*h)/((1+2*h)*(2+3*h)) := by
  rw [profit_eq hh, profit_eq hh]
  have h₁ : 1 + h ≠ 0 := by positivity
  have h₂ : 1 + 2*h ≠ 0 := by positivity
  have h₃ : 2 + 3*h ≠ 0 := by positivity
  cases i <;> cases h₀ : s false <;> cases h₄ : s true <;>
    simp [Function.update, h₀, h₄, jointGap] <;> field_simp <;> ring

theorem private_gain_gt_jointGap {h : ℝ} (hh : 0 < h)
    (i : Bool) (s : Bool → Bool) :
    jointGap h < (industry h).earnings (fun _ _ ↦ 1) i (Function.update s i false) -
      (industry h).earnings (fun _ _ ↦ 1) i (Function.update s i true) := by
  rw [private_gain_eq hh]
  unfold jointGap
  cases hs : s (!i)
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (sq_pos_of_pos hh)
      (mul_pos (show 0 < 2+3*h by positivity) (show 0 < 1+4*h by positivity))]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (sq_pos_of_pos hh)
      (mul_pos (show 0 < 2+3*h by positivity) (show 0 < 1+h by positivity))]

theorem joint_gain_le_jointGap {h : ℝ} (hh : 0 < h) (ht : h < 1 / 2)
    (i : Bool) (s : Bool → Bool) :
    profit h (Function.update s i false) - profit h (Function.update s i true) ≤ jointGap h := by
  rw [joint_gain_eq hh]
  cases hs : s (!i)
  · simp only [jointGap]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (sq_pos_of_pos hh)
      (mul_pos (show 0 < 1-2*h by linarith) (show 0 < 2+3*h by positivity))]
  · simp

/-- A positive fraction of any private gain is below every joint gain,
including when the rival prices differ across the two comparisons. -/
theorem private_joint_gain_bound {h : ℝ} (hh : 0 < h) (ht : h < 1 / 2)
    (i : Bool) (s y : Bool → Bool) :
    ((1-2*h)/(1+2*h)) *
      ((industry h).earnings (fun _ _ ↦ 1) i (Function.update y i false) -
       (industry h).earnings (fun _ _ ↦ 1) i (Function.update y i true)) <
    profit h (Function.update s i false) - profit h (Function.update s i true) := by
  have hp : (industry h).earnings (fun _ _ ↦ 1) i (Function.update y i false) -
      (industry h).earnings (fun _ _ ↦ 1) i (Function.update y i true) < h/(2+3*h) := by
    rw [private_gain_eq hh]
    cases hy : y (!i) <;> apply (div_lt_div_iff₀ (by positivity) (by positivity)).2 <;>
      nlinarith [mul_pos (sq_pos_of_pos hh) (show 0 < 2+3*h by positivity)]
  have hj : h*(1-2*h)/((1+2*h)*(2+3*h)) ≤
      profit h (Function.update s i false) - profit h (Function.update s i true) := by
    have hb := joint_gain_le_jointGap hh ht false low
    rw [joint_gain_eq hh] at hb
    simp only [low, Bool.false_eq_true, ↓reduceIte] at hb
    rw [joint_gain_eq hh]
    cases hs : s (!i)
    · exact le_rfl
    · exact hb
  have hc : 0 < (1-2*h)/(1+2*h) := div_pos (by linarith) (by positivity)
  have he : ((1-2*h)/(1+2*h)) * (h/(2+3*h)) =
      h*(1-2*h)/((1+2*h)*(2+3*h)) := by
    field_simp
  have hm := mul_lt_mul_of_pos_left hp hc
  rw [he] at hm
  exact hm.trans_le hj


/-- At identical noise levels, joint control always weakens the incentive to
offer a lower price. This comparison even allows different rival prices. -/
theorem joint_lt_private {h : ℝ} (hh : 0 < h) (i : Bool) (s y : Bool → Bool) :
    profit h (Function.update s i false) - profit h (Function.update s i true) <
      (industry h).earnings (fun _ _ ↦ 1) i (Function.update y i false) -
        (industry h).earnings (fun _ _ ↦ 1) i (Function.update y i true) := by
  by_cases ht : h < 1 / 2
  · exact (joint_gain_le_jointGap hh ht i s).trans_lt (private_gain_gt_jointGap hh i y)
  rw [joint_gain_eq hh]
  split
  · exact private_gain_gt_jointGap hh i y
  rw [private_gain_eq hh]
  split
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (sq_pos_of_pos hh) (by positivity : 0 < (2+3*h)*(5+2*h))]
  · apply (div_lt_div_iff_of_pos_right (by positivity)).2
    nlinarith [sq_pos_of_pos hh]

/-- Beyond the threshold, joint profit cannot increase when one price falls. -/
theorem joint_gain_nonpos {h : ℝ} (hh : 0 < h) (ht : 1 / 2 ≤ h)
    (i : Bool) (s : Bool → Bool) :
    profit h (Function.update s i false) - profit h (Function.update s i true) ≤ 0 := by
  rw [joint_gain_eq hh]
  have hn : h * (1 - 2 * h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith)
  unfold jointGap
  split <;> exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
