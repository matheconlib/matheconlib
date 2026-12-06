/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic.NormNum

/-!
# Equipment replacement: a Bellman fixed point

A good machine operated today earns two and stays good; replacement earns zero
and leaves it good. A bad machine operated today earns zero and remains bad;
replacement costs one and leaves it good. The discount is one half.
This example verifies the exact Bellman solution, not lifetime-policy optimality.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.EquipmentReplacement

/-- State true is good; action true replaces the machine. -/
def replacement : FiniteDecisionProblem Bool Bool where
  feasible := fun _ => Finset.univ
  feasible_nonempty := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun s a => match s, a with
    | true, false => 2
    | true, true => 0
    | false, false => 0
    | false, true => -1
  transition := fun s a => s || a

def candidate : Bool → ℝ := fun s => if s then 4 else 1

theorem candidate_fixed : replacement.bellman (1 / 2) candidate = candidate := by
  funext s
  cases s
  · calc
      replacement.bellman (1 / 2) candidate false =
          replacement.objective (1 / 2) candidate false true := by
        apply replacement.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;> norm_num [FiniteDecisionProblem.objective, replacement, candidate]
      _ = candidate false := by
        norm_num [FiniteDecisionProblem.objective, replacement, candidate]
  · calc
      replacement.bellman (1 / 2) candidate true =
          replacement.objective (1 / 2) candidate true false := by
        apply replacement.bellman_eq_of_isMax
        · exact Finset.mem_univ _
        · intro b _
          cases b <;> norm_num [FiniteDecisionProblem.objective, replacement, candidate]
      _ = candidate true := by
        norm_num [FiniteDecisionProblem.objective, replacement, candidate]

theorem valueFunction_eq_candidate :
    replacement.valueFunction (1 / 2) (by norm_num) = candidate :=
  (replacement.eq_valueFunction (1 / 2) (by norm_num) candidate_fixed).symm

end MathEconLib.DynamicProgramming.EquipmentReplacement
