/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
import MathEconLibExamples

/-! Regression checks of the worked cap examples, imported through the examples umbrella. -/

open MathEconLib.Competition.SupportingPrice MathEconLibExamples.Competition.Cap

example : (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_binding

example : (fun _ ↦ (2 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 5 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_slack

#print axioms twoFirmCapProblem_mem_capWelfareMaximizers_slack
