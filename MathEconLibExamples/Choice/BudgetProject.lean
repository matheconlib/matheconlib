/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Tactic.NormNum

/-!
# A budget-constrained project choice

Cancel, small, and large projects cost zero, one, and two, with values zero, one, and three.
At budget one, the small project maximizes feasible value. The infeasible large project has higher
value. The shared choice subtype theorem identifies exactly the same feasible maximizer without
any mechanism, payment, or incentive structure.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.BudgetProject

open MathEconLib MathEconLib.Preferences

inductive Project where
  | cancel | small | large
  deriving DecidableEq

instance : Fintype Project where
  elems := {.cancel, .small, .large}
  complete p := by cases p <;> simp

def cost : Project → ℕ
  | .cancel => 0
  | .small => 1
  | .large => 2

def value : Project → ℕ
  | .cancel => 0
  | .small => 1
  | .large => 3

def feasible : Set Project := {p | cost p ≤ 1}

theorem small_maximizes :
    Project.small ∈ Choice.maximizers (Preference.ofUtility value) feasible := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨by norm_num [feasible, cost], ?_⟩
  intro p hp
  cases p <;> norm_num [feasible, cost, value] at *

/-- The same project maximizes value on the feasible subtype, by the shared ordinal theorem. -/
theorem small_maximizes_subtype :
    (⟨Project.small, small_maximizes.1⟩ : feasible) ∈
      Choice.maximizers ((Preference.ofUtility value).comap Subtype.val) Set.univ :=
  (Choice.mem_maximizers_subtype_iff _ _).mpr small_maximizes

theorem large_infeasible_and_better :
    Project.large ∉ feasible ∧ value Project.small < value Project.large := by
  norm_num [feasible, cost, value]

end MathEconLib.Examples.Choice.BudgetProject
