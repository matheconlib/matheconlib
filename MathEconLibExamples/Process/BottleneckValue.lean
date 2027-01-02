/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Value of installed capacity after reoptimizing output

Isolate one stage from a series plant. The function g includes revenue and all
other stages' costs. Expanding this stage beyond installed capacity c costs p
per unit. Compare installed capacity c with c + d on a common output menu.
-/

@[expose] public section

namespace MathEconLibExamples.BottleneckValue

open MathEconLib MathEconLib.Preferences

/-- Operating profit net of purchases of extra capacity. -/
noncomputable def profit (g : ℝ → ℝ) (p c q : ℝ) : ℝ :=
  g q - p * max 0 (q - c)

/-- Amount of the upgrade used to displace purchased capacity. -/
noncomputable def used (c d q : ℝ) : ℝ := min d (max 0 (q - c))

variable {g : ℝ → ℝ} {p c d q r : ℝ} {S : Set ℝ}

theorem fixed_gain (g : ℝ → ℝ) (p c q : ℝ) (hd : 0 ≤ d) :
    profit g p (c + d) q - profit g p c q = p * used c d q := by
  have h : max 0 (q - c) - max 0 (q - (c + d)) = used c d q := by
    simp only [used, min_def, max_def]
    split_ifs <;> linarith
  rw [← h]
  unfold profit
  ring

/-- Exact gain at a changed output, deducting its old opportunity cost. -/
theorem changed_gain (g : ℝ → ℝ) (p c q r : ℝ) (hd : 0 ≤ d) :
    profit g p (c + d) r - profit g p c q =
      p * used c d r - (profit g p c q - profit g p c r) := by
  rw [← fixed_gain g p c r hd]
  ring

/-- Evaluate the fixed-output savings at the two optimal outputs to bracket value. -/
theorem value_bounds (hd : 0 ≤ d)
    (hq : q ∈ Choice.maximizers (Preference.ofUtility (profit g p c)) S)
    (hr : r ∈ Choice.maximizers (Preference.ofUtility (profit g p (c + d))) S) :
    p * used c d q ≤ profit g p (c + d) r - profit g p c q ∧
    profit g p (c + d) r - profit g p c q ≤ p * used c d r := by
  rw [Choice.mem_maximizers_ofUtility] at hq hr
  rw [← fixed_gain g p c q hd, ← fixed_gain g p c r hd]
  exact ⟨sub_le_sub (hr.2 hq.1) le_rfl, sub_le_sub_left (hq.2 hr.1) _⟩

/-- The full replacement price is realized when the old output absorbs the upgrade. -/
theorem full_value (hp : 0 ≤ p) (hd : 0 ≤ d) (h : c + d ≤ q)
    (hq : q ∈ Choice.maximizers (Preference.ofUtility (profit g p c)) S)
    (hr : r ∈ Choice.maximizers (Preference.ofUtility (profit g p (c + d))) S) :
    profit g p (c + d) r - profit g p c q = p * d := by
  obtain ⟨lo, hi⟩ := value_bounds hd hq hr
  have hu : used c d q = d := min_eq_left (le_max_of_le_right (by linarith))
  rw [hu] at lo
  exact le_antisymm (hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)) lo

/-- An upgrade pays exactly when some feasible output saves more than the fee
plus the profit sacrificed by switching to that output before the upgrade. -/
theorem worthwhile_iff (hd : 0 ≤ d)
    (hr : r ∈ Choice.maximizers (Preference.ofUtility (profit g p (c + d))) S) (fee : ℝ) :
    fee < profit g p (c + d) r - profit g p c q ↔
      ∃ y ∈ S, fee + (profit g p c q - profit g p c y) < p * used c d y := by
  rw [Choice.mem_maximizers_ofUtility] at hr
  constructor
  · intro h
    exact ⟨r, hr.1, by linarith [changed_gain g p c q r hd]⟩
  · rintro ⟨y, hy, h⟩
    have hb : profit g p (c + d) y ≤ profit g p (c + d) r := hr.2 hy
    linarith [changed_gain g p c q y hd]

/-- At output four the upgrade saves nothing, but raising output to six nets six. -/
example : used 4 2 4 = 0 ∧
    profit (fun q ↦ 3 * q) 5 (4 + 2) 6 - profit (fun q ↦ 3 * q) 5 4 4 = 6 := by
  norm_num [profit, used, min_def, max_def]

end MathEconLibExamples.BottleneckValue
