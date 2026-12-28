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
import Mathlib.Tactic.SplitIfs

/-!
# Pigou's rule and its converse on small problems

`twoFirmProblem` has two firms and linear damage `D T = T`, so the marginal damage is `1`
everywhere. Firm `0` has benefit `2x - x² / 2` and emits `1`; firm `1` has benefit `x / 2`, below
the charge, and emits `0`. Pigou's rule applies with firm `1` at the boundary of its feasible set.

Conversely, the benefits of `twoFirmProblem` are concave, so every welfare-maximizing profile is a
response to the unit charge (`twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers`).

`zeroTotalProblem` has benefits `-x` and damage `D T = T² / 2`: the marginal damage at total zero
is the one-sided derivative `0`, and the zero profile is a response to it, so Pigou's rule applies
at total zero.

`quadraticDamageProblem` exercises the rate evaluated at the candidate: benefits `5x - x² / 2` and
`x - x² / 2`, damage `D T = T² / 2`, so the marginal damage `T` varies with the total. The profile
`(5/2, 0)` responds to the charge `5/2 = D'(5/2)` and is welfare maximizing; the converse and the
equivalence then apply at that rate.

`kinkProblem` exercises the converse at total zero: one firm with benefit `x / 2` and damage
`D T = |T|`. The derivative of `D` within `[0, ∞)` at `0` is `1`, and the zero profile is a
response to the charge `1`; it is not a response to the charge `0`, the ordinary derivative of
`|·|` at `0` in Mathlib's convention.

`cappedProblem` exercises the weaker assumptions of the converse: one firm with benefit
`2 min(x, 1)` and damage `D T = min(T, 2)`. The damage is not convex on `[0, ∞)`, so Pigou's rule
does not apply, and the benefit has a kink at the optimum `1`, with slope `2` on the left and `0` on
the right. Welfare is `x` up to `1`, `2 - x` from `1` to `2` and `0` from `2` on, so `1` is optimal
by direct comparison, and the converse makes it a response to the charge `1 = D'(1)`.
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

/-- Two firms with quadratic damage: the marginal damage depends on the total. -/
def quadraticDamageProblem : Problem (Fin 2) where
  benefit i x := if i = 0 then 5 * x - x ^ 2 / 2 else x - x ^ 2 / 2
  damage T := T ^ 2 / 2

theorem sum_quadraticDamageProfile : ∑ i, ![(5 / 2 : ℝ), 0] i = 5 / 2 := by
  simp [Fin.sum_univ_two]

theorem concaveOn_quadraticDamageProblem_benefit (i : Fin 2) :
    ConcaveOn ℝ (Ici 0) (quadraticDamageProblem.benefit i) := by
  fin_cases i
  · convert ((concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 5)).sub
      ((convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) using 1
    ext x
    simp [quadraticDamageProblem]
    ring
  · convert ((concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 1)).sub
      ((convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) using 1
    ext x
    simp [quadraticDamageProblem]
    ring

theorem convexOn_quadraticDamageProblem_damage :
    ConvexOn ℝ (Ici 0) quadraticDamageProblem.damage := by
  convert (convexOn_pow 2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  ext T
  simp [quadraticDamageProblem]
  ring

theorem hasDerivWithinAt_quadraticDamageProblem_damage :
    HasDerivWithinAt quadraticDamageProblem.damage (5 / 2) (Ici 0)
      (∑ i, ![(5 / 2 : ℝ), 0] i) := by
  rw [sum_quadraticDamageProfile]
  have := ((hasDerivAt_pow 2 (5 / 2 : ℝ)).div_const 2).hasDerivWithinAt (s := Ici 0)
  convert this using 1 <;> norm_num [quadraticDamageProblem]

theorem quadraticDamageProblem_isTaxResponse :
    quadraticDamageProblem.IsTaxResponse (5 / 2) ![5 / 2, 0] := by
  refine Problem.isTaxResponse_iff.2 fun i ↦ ?_
  fin_cases i
  · exact ⟨by norm_num, fun x _ ↦ by
      simp [quadraticDamageProblem]; nlinarith [sq_nonneg (x - 5 / 2)]⟩
  · exact ⟨by norm_num, fun x (hx : (0 : ℝ) ≤ x) ↦ by
      simp [quadraticDamageProblem]; nlinarith [sq_nonneg x]⟩

theorem quadraticDamageProblem_mem_welfareMaximizers :
    ![(5 / 2 : ℝ), 0] ∈ quadraticDamageProblem.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isTaxResponse quadraticDamageProblem_isTaxResponse
    (Problem.supportsDamageAt_of_hasDerivWithinAt convexOn_quadraticDamageProblem_damage
      (by rw [sum_quadraticDamageProfile]; norm_num)
      hasDerivWithinAt_quadraticDamageProblem_damage)

/-- The converse at the candidate's marginal damage `5/2`. -/
theorem quadraticDamageProblem_isTaxResponse_of_mem_welfareMaximizers :
    quadraticDamageProblem.IsTaxResponse (5 / 2) ![5 / 2, 0] :=
  Problem.isTaxResponse_of_mem_welfareMaximizers concaveOn_quadraticDamageProblem_benefit
    hasDerivWithinAt_quadraticDamageProblem_damage quadraticDamageProblem_mem_welfareMaximizers

theorem quadraticDamageProblem_isTaxResponse_iff :
    quadraticDamageProblem.IsTaxResponse (5 / 2) ![5 / 2, 0] ↔
      ![(5 / 2 : ℝ), 0] ∈ quadraticDamageProblem.welfareMaximizers := by
  have hd := hasDerivWithinAt_quadraticDamageProblem_damage
  have h := Problem.isTaxResponse_derivWithin_iff concaveOn_quadraticDamageProblem_benefit
    convexOn_quadraticDamageProblem_damage hd.differentiableWithinAt
  rwa [hd.derivWithin (uniqueDiffOn_Ici 0 _ (by rw [sum_quadraticDamageProfile]; norm_num))]
    at h

/-- One firm, damage `|T|`: a kink at total zero. -/
def kinkProblem : Problem (Fin 1) where
  benefit _ x := x / 2
  damage T := |T|

theorem sum_kinkProfile : ∑ i, (0 : Fin 1 → ℝ) i = 0 := by
  simp

theorem concaveOn_kinkProblem_benefit (i : Fin 1) :
    ConcaveOn ℝ (Ici 0) (kinkProblem.benefit i) := by
  convert (concaveOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  ext x
  simp [kinkProblem]
  ring

theorem convexOn_kinkProblem_damage : ConvexOn ℝ (Ici 0) kinkProblem.damage :=
  (convexOn_id (convex_Ici (0 : ℝ))).congr fun _ hx ↦ (abs_of_nonneg hx).symm

theorem hasDerivWithinAt_kinkProblem_damage :
    HasDerivWithinAt kinkProblem.damage 1 (Ici 0) (∑ i, (0 : Fin 1 → ℝ) i) := by
  rw [sum_kinkProfile]
  exact (hasDerivWithinAt_id 0 (Ici 0)).congr_of_mem (fun _ hx ↦ abs_of_nonneg hx) le_rfl

/-- The rate is the derivative of the damage within `[0, ∞)` at total zero. -/
theorem derivWithin_kinkProblem_damage : derivWithin kinkProblem.damage (Ici 0) 0 = 1 := by
  have := hasDerivWithinAt_kinkProblem_damage
  rw [sum_kinkProfile] at this
  exact this.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

theorem kinkProblem_isTaxResponse : kinkProblem.IsTaxResponse 1 0 :=
  Problem.isTaxResponse_iff.2 fun _ ↦
    ⟨le_rfl, fun x (hx : (0 : ℝ) ≤ x) ↦ by simp [kinkProblem]; linarith⟩

theorem kinkProblem_mem_welfareMaximizers :
    (0 : Fin 1 → ℝ) ∈ kinkProblem.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isTaxResponse kinkProblem_isTaxResponse
    (Problem.supportsDamageAt_of_hasDerivWithinAt convexOn_kinkProblem_damage
      (by simp) hasDerivWithinAt_kinkProblem_damage)

/-- The converse at total zero, with the one-sided derivative `1`. -/
theorem kinkProblem_isTaxResponse_of_mem_welfareMaximizers : kinkProblem.IsTaxResponse 1 0 :=
  Problem.isTaxResponse_of_mem_welfareMaximizers concaveOn_kinkProblem_benefit
    hasDerivWithinAt_kinkProblem_damage kinkProblem_mem_welfareMaximizers

theorem kinkProblem_isTaxResponse_iff :
    kinkProblem.IsTaxResponse 1 0 ↔ (0 : Fin 1 → ℝ) ∈ kinkProblem.welfareMaximizers := by
  have h := Problem.isTaxResponse_derivWithin_iff concaveOn_kinkProblem_benefit
    convexOn_kinkProblem_damage hasDerivWithinAt_kinkProblem_damage.differentiableWithinAt
  rwa [sum_kinkProfile, derivWithin_kinkProblem_damage] at h

/-- The zero profile does not respond to the charge `0`. -/
theorem kinkProblem_not_isTaxResponse_zero : ¬ kinkProblem.IsTaxResponse 0 0 := fun h ↦ by
  have := isMaxOn_iff.1 (h.isMaxOn 0) 1 (by norm_num)
  norm_num [kinkProblem] at this

/-- One firm, benefit `2 min(x, 1)` and damage `min(T, 2)`: a benefit with a kink at `1` and a
nonconvex damage. -/
def cappedProblem : Problem (Fin 1) where
  benefit _ x := 2 * min x 1
  damage T := min T 2

theorem concaveOn_cappedProblem_benefit (i : Fin 1) :
    ConcaveOn ℝ (Ici 0) (cappedProblem.benefit i) :=
  (((concaveOn_id (convex_Ici (0 : ℝ))).inf (concaveOn_const 1 (convex_Ici 0))).smul
    (by norm_num : (0 : ℝ) ≤ 2)).congr fun _ _ ↦ by simp [cappedProblem]

/-- The damage is not convex: at `2`, the midpoint of `1` and `3`, it exceeds the average. -/
theorem not_convexOn_cappedProblem_damage :
    ¬ ConvexOn ℝ (Ici 0) cappedProblem.damage := fun h ↦ by
  have := h.2 (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (3 : ℝ) ∈ Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [cappedProblem, min_def] at this

theorem hasDerivWithinAt_cappedProblem_damage :
    HasDerivWithinAt cappedProblem.damage 1 (Ici 0) (∑ i, (1 : Fin 1 → ℝ) i) := by
  rw [show ∑ i, (1 : Fin 1 → ℝ) i = 1 by simp]
  refine ((hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_).hasDerivWithinAt
  filter_upwards [Iio_mem_nhds (one_lt_two : (1 : ℝ) < 2)] with T hT
  exact min_eq_left (mem_Iio.1 hT).le

/-- Emitting `1` maximizes welfare, by direct comparison and not through Pigou's rule. -/
theorem cappedProblem_mem_welfareMaximizers :
    (1 : Fin 1 → ℝ) ∈ cappedProblem.welfareMaximizers := by
  refine Problem.mem_welfareMaximizers_iff.2 ⟨fun _ ↦ by simp, fun e _ ↦ ?_⟩
  change ∑ i, 2 * min (e i) 1 - min (∑ i, e i) 2 ≤
    ∑ i, 2 * min ((1 : Fin 1 → ℝ) i) 1 - min (∑ i, (1 : Fin 1 → ℝ) i) 2
  simp only [Fin.sum_univ_one, Pi.one_apply, min_def]
  split_ifs <;> linarith

/-- The converse with a nonconvex damage and a benefit that is not differentiable at the optimum:
`1` responds to the charge `D'(1) = 1`. -/
theorem cappedProblem_isTaxResponse_of_mem_welfareMaximizers : cappedProblem.IsTaxResponse 1 1 :=
  Problem.isTaxResponse_of_mem_welfareMaximizers concaveOn_cappedProblem_benefit
    hasDerivWithinAt_cappedProblem_damage cappedProblem_mem_welfareMaximizers

end MathEconLibExamples.Competition.Pigou
