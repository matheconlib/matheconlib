/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.BellmanInformationOrder

/-!
# Controls for the Bellman information order

One state, two actions: `false` pays `0`, `true` pays `1`. The less-informed
problem may only play `false`; the more-informed problem may play either.
Positive: information has strictly positive value, certified by the one-step
strictness criterion. Boundary: equal menus have equal optimal values, by the
exact characterization. Falsifier: the reverse inequality fails — the order
direction is essential.
-/

@[expose] public section

namespace MathEconLibTest.BellmanInformationOrder

open MathEconLib.DynamicProgramming

/-- Less-informed problem: only the zero-reward action is feasible. -/
def lessInformed : FiniteMarkovDecisionProblem Unit Bool where
  feasible _ := {false}
  feasible_nonempty _ := ⟨false, by simp⟩
  reward _ a := if a then 1 else 0
  transitionProb _ _ _ := 1
  transitionProb_nonneg _ _ _ := by norm_num
  transitionProb_sum _ _ := by simp

/-- More-informed problem: both actions feasible, same rewards/transitions. -/
def moreInformed : FiniteMarkovDecisionProblem Unit Bool where
  feasible _ := {false, true}
  feasible_nonempty _ := ⟨false, by simp⟩
  reward _ a := if a then 1 else 0
  transitionProb _ _ _ := 1
  transitionProb_nonneg _ _ _ := by norm_num
  transitionProb_sum _ _ := by simp

private theorem informationLe_example :
    FiniteMarkovDecisionProblem.InformationLe lessInformed moreInformed :=
  ⟨rfl, rfl, fun _ => by
    intro a ha
    simp only [lessInformed, Finset.mem_singleton] at ha
    simp [moreInformed, ha]⟩

/-- The less-informed optimal value at discount `0` is `0`: its Bellman
maximizer is forced to the zero-reward action. -/
private theorem optimalValue_lessInformed :
    lessInformed.optimalValue 0 (by norm_num) () = 0 := by
  have hfix := congrFun (lessInformed.bellman_optimalValue 0 (by norm_num)) ()
  obtain ⟨a, ha, heq⟩ :=
    lessInformed.exists_bellman_eq 0 (lessInformed.optimalValue 0 (by norm_num)) ()
  have ha' : a = false := by
    simpa [lessInformed] using ha
  rw [← hfix, heq, ha']
  simp [FiniteMarkovDecisionProblem.objective, lessInformed]

/-- Positive control: strictly positive value of information, via the
one-step strictness criterion. -/
theorem value_of_information_strict_example :
    lessInformed.optimalValue 0 (by norm_num) () <
      moreInformed.optimalValue 0 (by norm_num) () := by
  refine FiniteMarkovDecisionProblem.lt_optimalValue_of_bellman_lt_optimalValue
    informationLe_example 0 (by norm_num) ?_
  rw [optimalValue_lessInformed]
  calc (0 : ℝ)
      = moreInformed.objective 0
          (lessInformed.optimalValue 0 (by norm_num)) () false := by
        simp [FiniteMarkovDecisionProblem.objective, moreInformed]
    _ < moreInformed.objective 0
          (lessInformed.optimalValue 0 (by norm_num)) () true := by
        simp [FiniteMarkovDecisionProblem.objective, moreInformed]
    _ ≤ moreInformed.bellman 0
          (lessInformed.optimalValue 0 (by norm_num)) () :=
        moreInformed.objective_le_bellman 0 _ () (by simp [moreInformed])

/-- Falsifier: the reverse value inequality fails; expanding the menu
strictly helps here, so the information-order direction cannot be flipped. -/
example :
    ¬ moreInformed.optimalValue 0 (by norm_num) () ≤
      lessInformed.optimalValue 0 (by norm_num) () := by
  intro hle
  have hlt :
      lessInformed.optimalValue 0 (by norm_num) () <
        moreInformed.optimalValue 0 (by norm_num) () := by
    refine FiniteMarkovDecisionProblem.lt_optimalValue_of_bellman_lt_optimalValue
      informationLe_example 0 (by norm_num) ?_
    rw [optimalValue_lessInformed]
    calc (0 : ℝ)
        < moreInformed.objective 0
            (lessInformed.optimalValue 0 (by norm_num)) () true := by
          simp [FiniteMarkovDecisionProblem.objective, moreInformed]
      _ ≤ moreInformed.bellman 0
            (lessInformed.optimalValue 0 (by norm_num)) () :=
          moreInformed.objective_le_bellman 0 _ () (by simp [moreInformed])
  exact absurd hle (not_le.mpr hlt)

/-- Boundary control: equal menus — zero value of information, certified by
the exact characterization in both directions. -/
example :
    lessInformed.optimalValue 0 (by norm_num) =
      lessInformed.optimalValue 0 (by norm_num) ∧
    lessInformed.bellman 0 (lessInformed.optimalValue 0 (by norm_num)) =
      lessInformed.optimalValue 0 (by norm_num) :=
  ⟨rfl, (FiniteMarkovDecisionProblem.optimalValue_eq_iff_bellman_eq
    (FiniteMarkovDecisionProblem.InformationLe.refl lessInformed)
    0 (by norm_num)).mp rfl⟩

/-- Value-of-information nonnegativity control at a positive discount. -/
example :
    0 ≤ moreInformed.optimalValue (1 / 2) (by norm_num) () -
      lessInformed.optimalValue (1 / 2) (by norm_num) () :=
  FiniteMarkovDecisionProblem.value_of_information_nonneg
    informationLe_example (1 / 2) (by norm_num) ()

end MathEconLibTest.BellmanInformationOrder
