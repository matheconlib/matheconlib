/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Welfare

/-! # Public contracts and zero-weight boundaries for finite weighted welfare -/

-- Helpers are local to these checks.
set_option linter.privateModule false

open MathEconLib.Preferences MathEconLib.Welfare

variable {I X : Type*} [Fintype I] {u : I → X → ℝ} {w : I → ℝ} {F : Set X} {x : X}

example (hw : ∀ i, 0 < w i) (hx : x ∈ F) (hmax : IsMaxOn (weightedWelfare u w) F x) :
    IsParetoEfficient (fun i ↦ Preference.ofUtility (u i)) F x :=
  isParetoEfficient_of_isMaxOn_weightedWelfare hw hx hmax

example (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (hx : x ∈ F)
    (hmax : IsMaxOn (weightedWelfare u w) F x) :
    IsWeaklyParetoEfficient (fun i ↦ Preference.ofUtility (u i)) F x :=
  isWeaklyParetoEfficient_of_isMaxOn_weightedWelfare hw hpos hx hmax

private def zeroWeightUtility (_ : Unit) (x : Bool) : ℝ := if x then 1 else 0

example :
    IsMaxOn (weightedWelfare zeroWeightUtility (fun _ ↦ 0)) Set.univ false ∧
      ¬ IsWeaklyParetoEfficient (fun i ↦ Preference.ofUtility (zeroWeightUtility i)) Set.univ
        false := by
  refine ⟨isMaxOn_iff.mpr (fun y _ ↦ by simp [weightedWelfare]), ?_⟩
  intro heff
  exact ((isWeaklyParetoEfficient_iff _ _ _).mp heff).2 true (Set.mem_univ _) (fun i ↦ by
    simp [Preference.ofUtility_lt_iff, zeroWeightUtility])

private def mixedWeight (i : Bool) : ℝ := if i then 1 else 0
private def mixedWeightUtility (i x : Bool) : ℝ := if !i && x then 1 else 0

example :
    IsMaxOn (weightedWelfare mixedWeightUtility mixedWeight) Set.univ false ∧
      IsWeaklyParetoEfficient (fun i ↦ Preference.ofUtility (mixedWeightUtility i)) Set.univ
        false ∧
      ¬ IsParetoEfficient (fun i ↦ Preference.ofUtility (mixedWeightUtility i)) Set.univ false := by
  have hzero (y : Bool) : weightedWelfare mixedWeightUtility mixedWeight y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases i <;> simp [mixedWeight, mixedWeightUtility]
  have hmax : IsMaxOn (weightedWelfare mixedWeightUtility mixedWeight) Set.univ false :=
    isMaxOn_iff.mpr (fun y _ ↦ by rw [hzero y, hzero false])
  refine ⟨hmax, isWeaklyParetoEfficient_of_isMaxOn_weightedWelfare ?_ ?_ trivial hmax, ?_⟩
  · intro i
    cases i <;> simp [mixedWeight]
  · exact ⟨true, by simp [mixedWeight]⟩
  · intro heff
    apply ((isParetoEfficient_iff _ _ _).mp heff).2 true (Set.mem_univ _)
    refine ⟨?_, false, ?_⟩
    · intro i
      cases i <;> simp [Preference.ofUtility_le_iff, mixedWeightUtility]
    · simp [Preference.ofUtility_lt_iff, mixedWeightUtility]
