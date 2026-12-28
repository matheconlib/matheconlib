/-
Copyright (c) 2026 Yoon-Jong Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoon-Jong Lee
-/
module

import MathEconLibExamples

/-!
# Regression checks for finite hidden-action worked examples

Imports the worked development through the `MathEconLibExamples` umbrella without duplicating
proofs.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.ContractTheory.HiddenAction MathEconLibExamples.ContractTheory.HiddenAction

namespace MathEconLibTest.ContractTheory.HiddenActionExamples

example : EffortIC twoActionLaw id twoActionCost wageICOnly true ∧
    ¬ Participates twoActionLaw id twoActionCost (3 / 4) wageICOnly true :=
  ⟨effortIC_wageICOnly, not_participates_wageICOnly⟩

example : Participates twoActionLaw id twoActionCost (3 / 4) wageParticipatesOnly true ∧
    ¬ EffortIC twoActionLaw id twoActionCost wageParticipatesOnly true :=
  ⟨participates_wageParticipatesOnly, not_effortIC_wageParticipatesOnly⟩

example : EffortIC twoActionLaw id twoActionCost wageTie true ∧
    EffortIC twoActionLaw id twoActionCost wageTie false ∧
    Participates twoActionLaw id twoActionCost (3 / 4) wageTie true ∧
    principalPayoff twoActionLaw twoActionReturn wageTie true = 7 / 4 :=
  ⟨effortIC_wageTie_true, effortIC_wageTie_false, participates_wageTie, principalPayoff_wageTie⟩

example : ¬ LimitedLiability wageNegativeFailure ∧ TransferCap 2 wageNegativeFailure ∧
    LimitedLiability wageAboveCapSuccess ∧ ¬ TransferCap 2 wageAboveCapSuccess :=
  ⟨not_limitedLiability_wageNegativeFailure, transferCap_wageNegativeFailure,
    limitedLiability_wageAboveCapSuccess, not_transferCap_wageAboveCapSuccess⟩

example : (targetNullLaw true).pmf false = 0 ∧ 0 < (targetNullLaw false).pmf false :=
  ⟨targetNullLaw_true_false, targetNullLaw_false_false⟩

example : EffortIC targetNullLaw id twoActionCost wageTargetNullNeg true ∧
    Participates targetNullLaw id twoActionCost (3 / 4) wageTargetNullNeg true ∧
    ¬ LimitedLiability wageTargetNullNeg :=
  ⟨effortIC_and_participates_wageTargetNullNeg.1, effortIC_and_participates_wageTargetNullNeg.2,
    wageTargetNullNeg_support_vs_limitedLiability.2⟩

example : ¬ TransferCap 2 wageTargetNullOverCap ∧
    ¬ EffortIC targetNullLaw id twoActionCost wageTargetNullOverCap true :=
  ⟨wageTargetNullOverCap_support_vs_cap_and_ic.2.1,
    wageTargetNullOverCap_support_vs_cap_and_ic.2.2⟩

example : EffortIC twoTaskLaw id twoTaskCost jointSuccessWage (taskPair true true) ∧
    Participates twoTaskLaw id twoTaskCost 0 jointSuccessWage (taskPair true true) ∧
    LimitedLiability jointSuccessWage ∧ TransferCap 2 jointSuccessWage :=
  ⟨effortIC_jointSuccessWage, feasible_jointSuccessWage.1, feasible_jointSuccessWage.2.1,
    feasible_jointSuccessWage.2.2⟩

example : asymmetricTaskWage (taskPair true false) ≠ asymmetricTaskWage (taskPair false true) ∧
    EffortIC twoTaskLaw id twoTaskCost asymmetricTaskWage (taskPair true false) ∧
    ¬ EffortIC twoTaskLaw id twoTaskCost asymmetricTaskWage (taskPair false true) :=
  ⟨asymmetricTaskWage_distinguishes, effortIC_asymmetricTaskWage.1, effortIC_asymmetricTaskWage.2⟩

end MathEconLibTest.ContractTheory.HiddenActionExamples
