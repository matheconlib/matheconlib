/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the worked Pigou and supporting-price examples, imported through the
examples umbrella. -/

public section

namespace MathEconLibTest.Competition.PigouExamples

open MathEconLib.Competition.Pigou MathEconLibExamples.Competition.Pigou

theorem twoFirmProblem_pin : ![(1 : ℝ), 0] ∈ twoFirmProblem.welfareMaximizers :=
  twoFirmProblem_mem_welfareMaximizers

theorem zeroTotalProblem_pin : (0 : Fin 2 → ℝ) ∈ zeroTotalProblem.welfareMaximizers :=
  zeroTotalProblem_mem_welfareMaximizers

theorem weightedProblem_pin : (fun _ ↦ (1 : ℝ)) ∈
    MathEconLibExamples.Competition.SupportingPrice.weightedProblem.welfareMaximizers :=
  MathEconLibExamples.Competition.SupportingPrice.weightedProblem_mem_welfareMaximizers

theorem twoFirmProblem_converse_pin {e : Fin 2 → ℝ} (he : e ∈ twoFirmProblem.welfareMaximizers) :
    twoFirmProblem.IsTaxResponse 1 e :=
  twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers he

theorem quadraticDamageProblem_converse_pin :
    quadraticDamageProblem.IsTaxResponse (5 / 2) ![5 / 2, 0] :=
  quadraticDamageProblem_isTaxResponse_of_mem_welfareMaximizers

theorem quadraticDamageProblem_iff_pin :
    quadraticDamageProblem.IsTaxResponse (5 / 2) ![5 / 2, 0] ↔
      ![(5 / 2 : ℝ), 0] ∈ quadraticDamageProblem.welfareMaximizers :=
  quadraticDamageProblem_isTaxResponse_iff

theorem quadraticDamageProblem_welfareMaximizers_pin :
    quadraticDamageProblem.welfareMaximizers = {![5 / 2, 0]} :=
  quadraticDamageProblem_welfareMaximizers

theorem quadraticDamageProblem_setOf_isTaxResponse_pin :
    {e | quadraticDamageProblem.IsTaxResponse (5 / 2) e} = {![5 / 2, 0]} :=
  quadraticDamageProblem_setOf_isTaxResponse

/-- The planner and the firms facing the charge `5/2` choose the same profiles. -/
theorem quadraticDamageProblem_agreement {e : Fin 2 → ℝ} :
    quadraticDamageProblem.IsTaxResponse (5 / 2) e ↔
      e ∈ quadraticDamageProblem.welfareMaximizers := by
  change e ∈ {e | quadraticDamageProblem.IsTaxResponse (5 / 2) e} ↔ _
  rw [quadraticDamageProblem_setOf_isTaxResponse, quadraticDamageProblem_welfareMaximizers]

theorem kinkProblem_derivWithin_pin :
    derivWithin kinkProblem.damage (Set.Ici 0) 0 = 1 :=
  derivWithin_kinkProblem_damage

theorem kinkProblem_converse_pin : kinkProblem.IsTaxResponse 1 0 :=
  kinkProblem_isTaxResponse_of_mem_welfareMaximizers

theorem kinkProblem_iff_pin :
    kinkProblem.IsTaxResponse 1 0 ↔ (0 : Fin 1 → ℝ) ∈ kinkProblem.welfareMaximizers :=
  kinkProblem_isTaxResponse_iff

theorem kinkProblem_not_isTaxResponse_zero_pin : ¬ kinkProblem.IsTaxResponse 0 0 :=
  kinkProblem_not_isTaxResponse_zero

theorem cappedProblem_not_convexOn_pin : ¬ ConvexOn ℝ (Set.Ici 0) cappedProblem.damage :=
  not_convexOn_cappedProblem_damage

theorem cappedProblem_pin : (1 : Fin 1 → ℝ) ∈ cappedProblem.welfareMaximizers :=
  cappedProblem_mem_welfareMaximizers

theorem cappedProblem_converse_pin : cappedProblem.IsTaxResponse 1 1 :=
  cappedProblem_isTaxResponse_of_mem_welfareMaximizers

theorem cappedProblem_not_supportsDamageAt_pin : ¬ cappedProblem.SupportsDamageAt 1 1 :=
  not_supportsDamageAt_cappedProblem

theorem cappedProblem_welfareMaximizers_pin : cappedProblem.welfareMaximizers = {1} :=
  cappedProblem_welfareMaximizers

theorem cappedProblem_setOf_isTaxResponse_pin : {e | cappedProblem.IsTaxResponse 1 e} = {1} :=
  cappedProblem_setOf_isTaxResponse

/-- The planner and the firm facing the unit charge choose the same profile, although that charge
does not support the damage. -/
theorem cappedProblem_agreement {e : Fin 1 → ℝ} :
    cappedProblem.IsTaxResponse 1 e ↔ e ∈ cappedProblem.welfareMaximizers := by
  change e ∈ {e | cappedProblem.IsTaxResponse 1 e} ↔ _
  rw [cappedProblem_setOf_isTaxResponse, cappedProblem_welfareMaximizers]

#print axioms zeroTotalProblem_mem_welfareMaximizers
#print axioms twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers
#print axioms kinkProblem_isTaxResponse_iff
#print axioms quadraticDamageProblem_welfareMaximizers
#print axioms quadraticDamageProblem_setOf_isTaxResponse
#print axioms cappedProblem_welfareMaximizers
#print axioms cappedProblem_setOf_isTaxResponse
#print axioms cappedProblem_isTaxResponse_of_mem_welfareMaximizers

end MathEconLibTest.Competition.PigouExamples

end
