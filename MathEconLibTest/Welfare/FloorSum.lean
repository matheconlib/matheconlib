/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Welfare.FloorSum
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Worst-off welfare regression

Two alternatives have utilities `(0,1)` and `(0,2)`. The first is maximin but dominated;
the aggregate tie-break retains only the second.
-/

@[expose] public section

namespace MathEconLibTest.Welfare.FloorSum
open MathEconLib MathEconLib.Welfare MathEconLib.Preferences

noncomputable def demoUtility (i : Fin 2) (b : Bool) : ℝ :=
  if i = 0 then 0 else if b then 2 else 1

noncomputable def demoPref (i : Fin 2) : Preference Bool :=
  Preference.ofUtility (demoUtility i)

theorem demoFloor (b : Bool) : floorScore demoUtility b = 0 := by
  apply le_antisymm
  · calc
      floorScore demoUtility b ≤ demoUtility 0 b := Finset.inf'_le _ (Finset.mem_univ _)
      _ = 0 := by simp [demoUtility]
  · unfold floorScore
    apply Finset.le_inf'
    intro i _
    fin_cases i <;> cases b <;> norm_num [demoUtility]

theorem floor_only_dominated :
    false ∈ floorMaximizers demoUtility Set.univ ∧
      ParetoImprovement demoPref false true ∧
      ¬ IsParetoEfficient demoPref Set.univ false := by
  have hmem : false ∈ floorMaximizers demoUtility Set.univ := by
    refine (Choice.mem_maximizers (Preference.ofUtility (floorScore demoUtility))).mpr
      ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
    change floorScore demoUtility b ≤ floorScore demoUtility false
    rw [demoFloor, demoFloor]
  have himp : ParetoImprovement demoPref false true := by
    refine ⟨(unanimousPreference_le_iff demoPref false true).mpr (fun i ↦ ?_), ⟨1, ?_⟩⟩
    · change demoUtility i false ≤ demoUtility i true
      fin_cases i <;> norm_num [demoUtility]
    · have hu : (demoPref 1).IsRepresentedBy (demoUtility 1) := fun _ _ ↦ Iff.rfl
      apply hu.lt_iff_lt.mpr
      norm_num [demoUtility]
  exact ⟨hmem, himp, fun he ↦
    ((isParetoEfficient_iff _ _ _).mp he).2 true (Set.mem_univ _) himp⟩

theorem demoTotal (b : Bool) : totalScore demoUtility b = if b then 2 else 1 := by
  cases b <;> norm_num [totalScore, Fin.sum_univ_two, demoUtility]

theorem refined_unique : floorSumMaximizers demoUtility Set.univ = {true} := by
  have ht : true ∈ floorMaximizers demoUtility Set.univ := by
    refine (Choice.mem_maximizers (Preference.ofUtility (floorScore demoUtility))).mpr
      ⟨Set.mem_univ _, fun b _ ↦ ?_⟩
    change floorScore demoUtility b ≤ floorScore demoUtility true
    rw [demoFloor, demoFloor]
  ext b
  cases b
  · constructor
    · intro h
      have hbad : totalScore demoUtility true ≤ totalScore demoUtility false :=
        ((Choice.mem_maximizers (Preference.ofUtility (totalScore demoUtility))).mp h).2 true ht
      norm_num [demoTotal] at hbad
    · intro h
      have hh : false = true := Set.mem_singleton_iff.mp h
      cases hh
  · simp only [Set.mem_singleton_iff, iff_true]
    refine (Choice.mem_maximizers (Preference.ofUtility (totalScore demoUtility))).mpr
      ⟨ht, fun b _ ↦ ?_⟩
    change totalScore demoUtility b ≤ totalScore demoUtility true
    cases b <;> norm_num [demoTotal]

theorem refined_efficient : IsParetoEfficient demoPref Set.univ true :=
  floorSum_pareto (u := demoUtility) (fun _ _ _ ↦ Iff.rfl)
    (by rw [refined_unique]; exact Set.mem_singleton true)

end MathEconLibTest.Welfare.FloorSum
