/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLibExamples

/-! Regression checks of the two-link network, imported through the examples umbrella. -/

open MathEconLib.Externalities.SupportingPrice MathEconLibExamples.Externalities.JointCaps

example : (fun _ ↦ (1 : ℝ)) ∈ twoLinkProblem.jointWelfareMaximizers linkLoad linkCapacity :=
  twoLinkProblem_mem_jointWelfareMaximizers

example : linkLoad 0 (twoLinkProblem.aggregate fun _ ↦ 1) = linkCapacity 0 :=
  linkLoad_zero_twoLinkProblem

example : linkLoad 1 (twoLinkProblem.aggregate fun _ ↦ 1) < linkCapacity 1 :=
  linkLoad_one_twoLinkProblem

example : tightFlow ∈ twoLinkProblem.jointWelfareMaximizers linkLoad tightLinkCapacity :=
  twoLinkProblem_mem_jointWelfareMaximizers_tight

example (k : Fin 2) : linkLoad k (twoLinkProblem.aggregate tightFlow) = tightLinkCapacity k :=
  linkLoad_twoLinkProblem_tightFlow k

#print axioms twoLinkProblem_mem_jointWelfareMaximizers
#print axioms twoLinkProblem_mem_jointWelfareMaximizers_tight
