/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLibExamples

/-! Regression checks of the worked permit example, imported through the examples umbrella. -/

open MathEconLib.Competition.SupportingPrice MathEconLibExamples.Competition.Cap
  MathEconLibExamples.Competition.Permits

example : twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 2 1 fun _ ↦ 1 :=
  twoFirmCapProblem_isPermitEquilibrium

example : (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_permits

#print axioms twoFirmCapProblem_mem_capWelfareMaximizers_permits
