/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.Cancellation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A binding date can change the effect

The two donors have opposite pre paths. Holding the treated row and donor
penalty fixed, vary only the donor post outcomes. At zero both fits are
interior. At two the time fit must put all mass on the first date.
-/

set_option linter.privateModule false
open MathEconLib.Probability MathEconLib.Examples.Econometrics.SyntheticDiD

namespace MathEconLibTest.Econometrics.SyntheticDiDClosedForm

noncomputable section

private def panel (z : ℝ) : Panel (Fin 2) Unit (Fin 2) Unit
  | .inl c, .inl t => ![![1, -1], ![-1, 1]] c t
  | .inl c, .inr _ => ![z, -z] c
  | .inr _, .inl t => ![1, -1] t
  | .inr _, .inr _ => 3

private def w : FinDist (Fin 2) :=
  ⟨![3/4, 1/4], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

private def only : FinDist Unit := FinDist.pure ()

@[local simp] private theorem w_apply (i : Fin 2) : w i = ![(3:ℝ)/4, 1/4] i := rfl

private theorem donor_fit (z : ℝ) : unitFit only (panel z) 4 w 0 := by
  apply isFit_of_support_kkt _ _ (by norm_num) _ _ 2
  · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  · intro i _
    fin_cases i <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

private def both : FinDist (Fin 2) :=
  ⟨![1/2, 1/2], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

@[local simp] private theorem both_apply (i : Fin 2) : both i = ![(1:ℝ)/2, 1/2] i := rfl

example : contrast w only both only (panel 0) = 3 := by
  have ht : timeFit only (panel 0) 0 both 0 := by
    apply isFit_of_support_kkt _ _ (by norm_num) _ _ 0
    · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t _
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
  rw [contrast_eq_timeRegressionEffect_of_interior w only both only (panel 0)
    (by norm_num) (donor_fit 0) ht (by intro i; fin_cases i <;> norm_num)
    (by intro t; fin_cases t <;> norm_num)]
  norm_num [timeRegressionEffect, panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

private def first : FinDist (Fin 2) := FinDist.pure 0

@[local simp] private theorem first_apply (i : Fin 2) : first i = if 0 = i then 1 else 0 := rfl

/-- The shortcut alone would report two. The actual synthetic DiD estimate is 3/2. -/
example : unitFit only (panel 2) 4 w 0 ∧ timeFit only (panel 2) 0 first 0 ∧
    timeRegressionEffect only first only (panel 2) 0 = 2 ∧
    contrast w only first only (panel 2) = 3/2 := by
  refine ⟨donor_fit 2, ?_, ?_, ?_⟩
  · apply isFit_of_support_kkt _ _ (by norm_num) _ _ (-2)
    · norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]
    · intro t h
      fin_cases t <;> norm_num [panel, only, FinDist.expect, FinDist.pure,
        Fin.sum_univ_succ] at *
  · norm_num [timeRegressionEffect, only, panel, FinDist.expect, FinDist.pure,
      Fin.sum_univ_succ]
  · norm_num [contrast, only, panel, FinDist.expect, FinDist.pure, Fin.sum_univ_succ]

end
end MathEconLibTest.Econometrics.SyntheticDiDClosedForm
