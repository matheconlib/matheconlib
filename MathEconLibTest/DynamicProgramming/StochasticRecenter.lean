/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib

/-! Two-state reward-recentering regression and public API pins. -/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibTest

/-- Two absorbing states, with a unit bonus for the second action. -/
def recenterBonusModel : Model Bool Bool where
  menu := fun _ ↦ Finset.univ
  available := fun _ ↦ Finset.univ_nonempty
  row := fun s _ ↦ FinDist.pure s
  reward := fun _ a ↦ if a then 1 else 0

/-- A potential shift preserves action comparisons, not absolute welfare
levels. The true state loses four units of value while the false state
is unchanged. -/
def recenterTrial (s : Bool) : ℝ := if s then 4 else 0

theorem recenterBonus_value :
    valueFunction recenterBonusModel (1/2) (by norm_num) = fun _ ↦ 2 := by
  symm
  apply (contracts recenterBonusModel (1/2) (by norm_num)).fixedPoint_unique
  funext s
  apply le_antisymm
  · obtain ⟨a,_,he⟩ := attained recenterBonusModel (1/2) (fun _ ↦ 2) s
    rw [he]
    cases a <;> norm_num [score,recenterBonusModel,FinDist.expect_pure]
  · have h := score_le_bellman recenterBonusModel (1/2) (fun _ ↦ 2) s
      (a := true) (by simp [recenterBonusModel])
    norm_num [score,recenterBonusModel,FinDist.expect_pure] at h
    exact h

theorem recenterBonus_shifted_value :
    valueFunction (recenterBonusModel.recenter (1/2) recenterTrial) (1/2) (by norm_num) =
      fun s ↦ if s then -2 else 2 := by
  rw [valueFunction_recenter,recenterBonus_value]
  funext s
  cases s <;> norm_num [recenterTrial]

theorem recenterBonus_gap (s : Bool) :
    gap (recenterBonusModel.recenter (1/2) recenterTrial) (1/2) (fun _ ↦ 0) s true false =
      1 := by
  rw [gap_recenter]
  simp [gap,score,recenterBonusModel,FinDist.expect_pure]

#check @score_recenter
#check @bellman_recenter
#check @gap_recenter
#check @valueFunction_recenter
#check @recenter_optimum_reward_nonpos
#check @recenter_optimum_reward_zero_iff

#print axioms score_recenter
#print axioms bellman_recenter
#print axioms gap_recenter
#print axioms valueFunction_recenter
#print axioms recenter_optimum_reward_nonpos
#print axioms recenter_optimum_reward_zero_iff
#print axioms recenterBonus_value
#print axioms recenterBonus_shifted_value
#print axioms recenterBonus_gap

end MathEconLibTest
