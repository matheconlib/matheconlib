/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
import MathEconLibExamples

/-! Regression checks of the worked Pigou and supporting-price examples, imported through the
examples umbrella. -/

open MathEconLib.Competition.Pigou MathEconLibExamples.Competition.Pigou

example : ![(1 : ℝ), 0] ∈ twoFirmProblem.welfareMaximizers :=
  twoFirmProblem_mem_welfareMaximizers

example : (0 : Fin 2 → ℝ) ∈ zeroTotalProblem.welfareMaximizers :=
  zeroTotalProblem_mem_welfareMaximizers

example : (fun _ ↦ (1 : ℝ)) ∈
    MathEconLibExamples.Competition.SupportingPrice.weightedProblem.welfareMaximizers :=
  MathEconLibExamples.Competition.SupportingPrice.weightedProblem_mem_welfareMaximizers

example {e : Fin 2 → ℝ} (he : e ∈ twoFirmProblem.welfareMaximizers) :
    twoFirmProblem.IsTaxResponse 1 e :=
  twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers he

#print axioms zeroTotalProblem_mem_welfareMaximizers
#print axioms twoFirmProblem_isTaxResponse_of_mem_welfareMaximizers
