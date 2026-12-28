/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-!
# DepletionTreaty public API and application
-/

public section

open MathEconLib.Optimization.DepletionTreaty

namespace MathEconLibTest.Optimization.DepletionTreaty

/-- The first country can gain four by defecting. The second has no immediate gain. -/
def deviation (i : Bool) : ℝ := if i then 6 else 2

example : (∃ t : Bool → ℝ, (∑ i, t i) = 0 ∧ ∀ i,
    (1 - 1 / 2) * deviation i + 1 / 2 * 0 ≤ 2 + t i) ∧
    ¬ (∀ i, (1 - 1 / 2) * deviation i + 1 / 2 * 0 ≤ 2 + (0 : ℝ)) := by
  constructor
  · apply (treaty_iff true (fun _ ↦ 2) deviation (fun _ ↦ 0) (1 / 2)).2
    norm_num [Fintype.sum_bool, deviation]
  · intro h
    have hh := h true
    norm_num [deviation] at hh

example (b : ℝ) :
    (∃ t : Bool → ℝ, (∑ i, t i) = 0 ∧ ∀ i,
      (1 - b) * deviation i + b * 0 ≤ 2 + t i) ↔ 1 / 2 ≤ b := by
  rw [patience_iff true (fun _ ↦ 2) deviation (fun _ ↦ 0) b
    (by norm_num [Fintype.sum_bool, deviation])]
  norm_num [Fintype.sum_bool, deviation]

example (C D F b t : ℝ) :
    (1 - b) * D + b * F ≤ C + t ↔ (1 - b) * (D - C) - b * (C - F) ≤ t :=
  deterrence_iff C D F b t

end MathEconLibTest.Optimization.DepletionTreaty
