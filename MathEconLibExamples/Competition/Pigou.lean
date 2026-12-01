/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Competition.Pigou

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pigou's rule on two small problems

`twoFirmProblem` has two firms and linear damage `D T = T`, so the marginal damage is `1`
everywhere. Firm `0` has benefit `2x - x² / 2` and emits `1`; firm `1` has benefit `x / 2`, below
the charge, and emits `0`. Pigou's rule applies with firm `1` at the boundary of its feasible set.

Conversely, the benefits of `twoFirmProblem` are concave, so every welfare-maximizing profile is a
response to the unit charge (`twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers`).

`zeroTotalProblem` has benefits `-x` and damage `D T = T² / 2`: the marginal damage at total zero
is the one-sided derivative `0`, and the zero profile is a response to it, so Pigou's rule applies
at total zero.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.Pigou

open Set MathEconLib.Competition.Pigou

/-- Two firms with linear damage. -/
def twoFirmProblem : Problem (Fin 2) where
  benefit i x := if i = 0 then 2 * x - x ^ 2 / 2 else x / 2
  damage T := T

theorem derivWithin_twoFirmProblem_damage {S : ℝ} (hS : 0 ≤ S) :
    derivWithin twoFirmProblem.damage (Ici 0) S = 1 :=
  (hasDerivWithinAt_id S (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 S hS)

theorem twoFirmProblem_isTaxResponse : twoFirmProblem.IsTaxResponse 1 ![1, 0] := by
  refine Problem.isTaxResponse_iff.2 fun i ↦ ?_
  fin_cases i
  · exact ⟨by norm_num, fun x _ ↦ by simp [twoFirmProblem]; nlinarith [sq_nonneg (x - 1)]⟩
  · exact ⟨by norm_num, fun x (hx : (0 : ℝ) ≤ x) ↦ by simp [twoFirmProblem]; linarith⟩

/-- Pigou's rule applies, with firm `1` at the boundary of its feasible set. -/
theorem twoFirmProblem_mem_welfareMaximizers :
    ![(1 : ℝ), 0] ∈ twoFirmProblem.welfareMaximizers := by
  refine Problem.mem_welfareMaximizers_of_pigou (convexOn_id (convex_Ici 0))
    differentiableWithinAt_id ?_
  rw [derivWithin_twoFirmProblem_damage (by simp [Fin.sum_univ_two])]
  exact twoFirmProblem_isTaxResponse

theorem concaveOn_twoFirmProblem_benefit (i : Fin 2) :
    ConcaveOn ℝ (Ici 0) (twoFirmProblem.benefit i) := by
  fin_cases i
  · convert ((concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 2)).sub
      ((convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) using 1
    ext x
    simp [twoFirmProblem]
    ring
  · convert (concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
    ext x
    simp [twoFirmProblem]
    ring

/-- The converse of Pigou's rule: every welfare-maximizing profile responds to the unit charge,
the marginal damage. -/
theorem twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers {e : Fin 2 → ℝ}
    (he : e ∈ twoFirmProblem.welfareMaximizers) : twoFirmProblem.IsTaxResponse 1 e :=
  Problem.isTaxResponse_of_mem_welfareMaximizers concaveOn_twoFirmProblem_benefit
    (hasDerivWithinAt_id _ _) he

/-- Benefits `-x` and quadratic damage. -/
def zeroTotalProblem : Problem (Fin 2) where
  benefit _ x := -x
  damage T := T ^ 2 / 2

theorem hasDerivWithinAt_zeroTotalProblem_damage :
    HasDerivWithinAt zeroTotalProblem.damage 0 (Ici 0) 0 := by
  have := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).hasDerivWithinAt (s := Ici 0)
  simpa [zeroTotalProblem] using this

/-- Pigou's rule at total zero, through the one-sided derivative of the damage. -/
theorem zeroTotalProblem_mem_welfareMaximizers :
    (0 : Fin 2 → ℝ) ∈ zeroTotalProblem.welfareMaximizers := by
  have hD : ConvexOn ℝ (Ici 0) zeroTotalProblem.damage :=
    by convert (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
       ext T; simp [zeroTotalProblem]; ring
  have hd := hasDerivWithinAt_zeroTotalProblem_damage
  refine Problem.mem_welfareMaximizers_of_pigou hD (by simpa using hd.differentiableWithinAt) ?_
  rw [show ∑ i, (0 : Fin 2 → ℝ) i = 0 by simp,
    hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
  exact Problem.isTaxResponse_iff.2 fun _ ↦
    ⟨le_rfl, fun x (hx : (0 : ℝ) ≤ x) ↦ by simp [zeroTotalProblem]; linarith⟩

end MathEconLibExamples.Competition.Pigou
