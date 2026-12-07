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

namespace MathEconLibTest.Externalities.PigouExamples

open MathEconLib.Externalities.Pigou MathEconLibExamples.Externalities.Pigou

theorem twoFirmProblem_pin : ![(1 : ℝ), 0] ∈ twoFirmProblem.welfareMaximizers :=
  twoFirmProblem_mem_welfareMaximizers

theorem zeroTotalProblem_pin : (0 : Fin 2 → ℝ) ∈ zeroTotalProblem.welfareMaximizers :=
  zeroTotalProblem_mem_welfareMaximizers

theorem weightedProblem_pin : (fun _ ↦ (1 : ℝ)) ∈
    MathEconLibExamples.Externalities.SupportingPrice.weightedProblem.welfareMaximizers :=
  MathEconLibExamples.Externalities.SupportingPrice.weightedProblem_mem_welfareMaximizers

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

#print axioms zeroTotalProblem_mem_welfareMaximizers
#print axioms twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers
#print axioms kinkProblem_isTaxResponse_iff

end MathEconLibTest.Externalities.PigouExamples

end
