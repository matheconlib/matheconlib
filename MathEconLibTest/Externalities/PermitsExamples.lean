/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLibExamples

/-! Regression checks of the worked permit example, imported through the examples umbrella. -/

open MathEconLib.Externalities.SupportingPrice MathEconLibExamples.Externalities.Cap
  MathEconLibExamples.Externalities.Permits

example : twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 2 1 fun _ ↦ 1 :=
  twoFirmCapProblem_isPermitEquilibrium

example : twoFirmCapProblem.IsPermitEquilibrium LinearMap.id 5 0 fun _ ↦ 2 :=
  twoFirmCapProblem_isPermitEquilibrium_slack

example : IsMaxOn twoFirmCapProblem.totalBenefit
    (twoFirmCapProblem.capFeasibleProfiles LinearMap.id 2) fun _ ↦ 1 :=
  twoFirmCapProblem_isMaxOn_totalBenefit

example : (fun _ ↦ (1 : ℝ)) ∈ twoFirmCapProblem.capWelfareMaximizers LinearMap.id 2 :=
  twoFirmCapProblem_mem_capWelfareMaximizers_permits

#print axioms twoFirmCapProblem_mem_capWelfareMaximizers_permits
