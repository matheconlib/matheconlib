/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLibExamples

/-! Regression checks of the worked cap examples, imported through the examples umbrella. -/

open MathEconLib.Externalities.SupportingPrice MathEconLibExamples.Externalities.Cap

example : (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_binding

example : (fun _ ↦ (2 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 5 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_slack

example : (fun _ ↦ (1 : ℝ)) ∈ oneFirmCapProblem.capWelfareMaximizers ((2 : ℝ) • LinearMap.id) 2 :=
  oneFirmCapProblem_mem_capWelfareMaximizers

example : SupportsOn (Set.Iic 1) oneFirmCapProblem.damage LinearMap.id 1 :=
  supportsOn_Iic_oneFirmCapProblem

example : ¬ SupportsOn Set.univ oneFirmCapProblem.damage LinearMap.id 1 :=
  not_supportsOn_univ_oneFirmCapProblem

#print axioms twoFirmCapProblem_mem_capWelfareMaximizers_slack
#print axioms oneFirmCapProblem_mem_capWelfareMaximizers
