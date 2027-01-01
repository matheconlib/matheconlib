/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.CorridorActivation
import Mathlib.Tactic.NormNum

/-!
# Corridor activation and reserve procurement controls

One unaffected cut needs one reserve unit, and the initially worse cut needs two.
A three-unit line expansion is offered, but only its first unit relieves shortage.
Reserve costs four per unit; expansion costs one per unit plus a fixed fee.
-/

@[expose] public noncomputable section
namespace MathEconLibTest.CorridorActivation

open MathEconLib.Examples.Energy.CorridorActivation

theorem useful_one : useful 1 2 3 = 1 := by
  norm_num [useful]

/-- With a two-unit fee the plan uses one corridor unit and one reserve unit. -/
theorem active_control :
    selected 1 2 3 4 1 2 = (1, 1) ∧
      minimumCost 1 2 3 4 1 2 = 7 := by
  norm_num [selected, minimumCost, saving, useful, baseline]

/-- Both budget decisions consume the actual native program certificate. -/
theorem exact_budget :
    (∃ z ∈ (program 1 2 3 4 1 2).feasible, cost 4 1 2 z ≤ 7) ∧
    ¬ (∃ z ∈ (program 1 2 3 4 1 2).feasible, cost 4 1 2 z ≤ 6) := by
  rw [budget_iff 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    budget_iff 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [minimumCost, saving, useful, baseline]

/-- With fee exactly three there is no strict saving, although positive expansion
is a second optimal plan. -/
theorem tie_control :
    selected 1 2 3 4 1 3 = (0, 2) ∧
    minimumCost 1 2 3 4 1 3 = 8 ∧
    (1, 1) ∈ (program 1 2 3 4 1 3).feasible ∧ cost 4 1 3 (1, 1) = 8 := by
  rw [mem_feasible_iff]
  norm_num [selected, minimumCost, saving, useful, baseline, cost]

/-- A higher fee eliminates an otherwise profitable marginal upgrade. -/
theorem high_fee_control :
    ¬ ∃ z ∈ (program 1 2 3 4 1 4).feasible, cost 4 1 4 z < 8 := by
  have h := strict_upgrade_iff (U := 1) (M := 2) (X := 3) (p := 4) (c := 1) (F := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : (4 : ℝ) * baseline 1 2 = 8 := by norm_num [baseline]
  rw [he] at h
  intro hex
  have bad := h.mp hex
  norm_num [useful] at bad

/-- More available line capacity is not more useful capacity:
expanding by all three costs nine, despite being physically feasible. -/
theorem oversizing_control :
    (3, 1) ∈ (program 1 2 3 4 1 2).feasible ∧
      cost 4 1 2 (3, 1) = 9 ∧
      minimumCost 1 2 3 4 1 2 < cost 4 1 2 (3, 1) := by
  rw [mem_feasible_iff]
  norm_num [cost, minimumCost, saving, useful, baseline]

end MathEconLibTest.CorridorActivation
