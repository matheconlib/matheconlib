/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import MathEconLib

/-! Sharp one-state control and public signature pins for menu pruning. -/

@[expose] public section
noncomputable section
open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal
namespace MathEconLibTest

def pruningModel : Model Unit Bool where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun _ a => if a then 1 else 0
  row := fun _ _ => FinDist.pure ()

def pruningMenu : Unit → Finset Bool := fun _ => {false}

theorem pruningMenu_nonempty (s : Unit) : (pruningMenu s).Nonempty := by
  simp [pruningMenu]

theorem pruningOriginal_value :
    valueFunction pruningModel (1/2) (by norm_num) = fun _ => 2 := by
  symm
  apply (contracts pruningModel (1/2) (by norm_num)).fixedPoint_unique
  funext s
  apply le_antisymm
  · obtain ⟨a,_,he⟩ := attained pruningModel (1/2) (fun _ => 2) s
    rw [he]
    cases a <;> norm_num [score,pruningModel,FinDist.expect_pure]
  · have h := score_le_bellman pruningModel (1/2) (fun _ => 2) s
      (a:=true) (by simp [pruningModel])
    norm_num [score,pruningModel,FinDist.expect_pure] at h
    exact h

theorem pruningReduced_value :
    valueFunction (pruningModel.restrictMenu pruningMenu pruningMenu_nonempty)
      (1/2) (by norm_num)=fun _ => 0 := by
  symm
  apply (contracts (pruningModel.restrictMenu pruningMenu pruningMenu_nonempty)
    (1/2) (by norm_num)).fixedPoint_unique
  funext s
  obtain ⟨a,ha,he⟩ := attained (pruningModel.restrictMenu pruningMenu pruningMenu_nonempty)
    (1/2) (fun _ => 0) s
  have hfalse : a=false := by simpa [Model.restrictMenu,pruningMenu] using ha
  rw [he,hfalse]
  norm_num [score,Model.restrictMenu,pruningModel,FinDist.expect_pure]

/-- Deleting the last maximizing action loses exactly two discounted
units, although the local loss at the original value is only one. -/
theorem pruningSharp :
    (∀ s, ∃ a∈pruningMenu s, valueFunction pruningModel (1/2) (by norm_num) s-1≤
      score pruningModel (1/2) (valueFunction pruningModel (1/2) (by norm_num)) s a) ∧
    (1-((1/2:ℝ≥0):ℝ))*(valueFunction pruningModel (1/2) (by norm_num) ()-
      valueFunction (pruningModel.restrictMenu pruningMenu pruningMenu_nonempty)
        (1/2) (by norm_num) ())=1 := by
  rw [pruningOriginal_value,pruningReduced_value]
  constructor
  · intro s
    refine ⟨false,by simp [pruningMenu],?_⟩
    norm_num [score,pruningModel,FinDist.expect_pure]
  · norm_num

#check @bellman_restrictMenu_le
#check @value_restrictMenu_eq_iff
#check @value_restrictMenu_le
#check @normalized_pruning_loss_le
#check @pruning_loss_le
#check @prune_to_singleton

#print axioms bellman_restrictMenu_le
#print axioms value_restrictMenu_eq_iff
#print axioms value_restrictMenu_le
#print axioms normalized_pruning_loss_le
#print axioms pruning_loss_le
#print axioms prune_to_singleton
#print axioms pruningOriginal_value
#print axioms pruningReduced_value
#print axioms pruningSharp

end MathEconLibTest
