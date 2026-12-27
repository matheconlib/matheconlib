/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Optimization.CappedDispatch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Regression tests for plant feedstock allocation. -/

namespace MathEconLibTest.CappedDispatch

open MathEconLib.CappedDispatch

private def cap (i : Bool) : ℝ := if i then 4 else 3
private def plan (i : Bool) : ℝ := if i then 4 else 1
private def margin (i : Bool) : ℝ := if i then 8 else 3

/-- The high-margin line is full. Up to two more tonnes can earn three per tonne.
The expanded plan is still optimal, including at the capacity breakpoint. -/
example (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 2) :
    let z := fun i ↦ plan i + if i = false then d else 0
    z ∈ available cap (5 + d) ∧ IsMaxOn (profit margin) (available cap (5 + d)) z ∧
      profit margin z - profit margin plan = 3 * d := by
  have hx : plan ∈ available cap 5 := by
    norm_num [available, plan, cap, Fintype.sum_bool, Bool.forall_bool]
  have h : Supports cap margin plan 3 := by
    norm_num [Supports, cap, plan, margin, Bool.forall_bool]
  apply h.expand hx (by norm_num) (by norm_num [Fintype.sum_bool, plan]) false rfl hd
  change (1 : ℝ) + d ≤ 3
  linarith

/-- Every split of one tonne between two tied lines is optimal. -/
example (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    IsMaxOn (profit (fun _ ↦ 3)) (fixed cap 1) (fun i ↦ if i then a else 1 - a) := by
  apply (fixed_iff ?_).mpr
  · exact ⟨3, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> simp <;> linarith
  · intro i
    cases i <;> simp [cap] <;> linarith
  · simp

/-- Running a loss-making process is avoidable when stock can be left unused. -/
example : IsMaxOn (profit (fun _ ↦ -1)) (available cap 5) (fun _ ↦ 0) := by
  apply (available_iff ?_).mpr
  · exact ⟨0, by norm_num [Supports], le_rfl, zero_mul _⟩
  norm_num [available, cap, Bool.forall_bool]

end MathEconLibTest.CappedDispatch
