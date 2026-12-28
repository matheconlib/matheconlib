/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib
import MathEconLibExamples.GameTheory.ProsecutorJudge
import Mathlib.Tactic.NormNum

/-!
# Decision value and the prosecutor's objective

Garbling full disclosure into the Kamenica–Gentzkow signal lowers the judge's accuracy
while raising the conviction probability under the stated tie-break.
-/

open MathEconLib.Probability MathEconLib.Probability.FinDist MathEconLib.GameTheory
open MathEconLib.GameTheory.Persuasion MathEconLib.Decision

namespace MathEconLibTest.GameTheory.PersuasionDecisionValue

example {Ω S A Z : Type*} [Fintype Ω] [Fintype S] [Fintype A] [Nonempty A] [Fintype Z]
    (p : FinDist Ω) (π : Ω → FinDist S) (K : S → FinDist Z) (u : Ω → A → ℝ) :
    senderValue p (fun ω ↦ finMixture (π ω) K) (receiverValue u) ≤
      senderValue p π (receiverValue u) :=
  senderValue_receiverValue_garble_le p π u K

-- The unsent recommendation has zero weight, even with negative payoffs and tied actions.
example (p : FinDist Bool) :
    senderValue p (fun _ ↦ FinDist.pure true)
      (receiverValue (fun (_ _ : Bool) ↦ -1)) = -1 := by
  let ρ : Bool → FinDist Bool := fun _ ↦ FinDist.pure true
  let u := fun (_ _ : Bool) ↦ (-1 : ℝ)
  have hob : BayesCorrelated.IsObedient (receiverGame u) p noSignal (recommendationRule ρ) := by
    rw [isObedient_iff_posterior]
    exact fun _ _ _ ↦ le_rfl
  rw [← decisionValue_eq_senderValue, ← (isObedient_iff_rulePayoff_eq_decisionValue p u ρ).mp hob]
  simp only [rulePayoff, u, expect_const]

open MathEconLibExamples.GameTheory.ProsecutorJudge

example :
    (∀ ω, finMixture (fullDisclosure ω) kgSignal = kgSignal ω) ∧
    senderValue prior kgSignal (receiverValue judgeUtility) <
      senderValue prior fullDisclosure (receiverValue judgeUtility) ∧
    senderValue prior fullDisclosure convicts < senderValue prior kgSignal convicts := by
  have kg_accuracy :
      senderValue prior kgSignal (receiverValue judgeUtility) = 7 / 10 := by
    have h := (isObedient_iff_rulePayoff_eq_decisionValue prior judgeUtility kgSignal).mp
      isObedient_kgSignal
    have ht : (kgSignal true).pmf true = 1 := FinDist.pure_pmf_self true
    have hf : (kgSignal false).pmf false = 4 / 7 := rfl
    rw [← decisionValue_eq_senderValue, ← h]
    simp only [rulePayoff, expect_eq_sum, Fintype.sum_bool, smul_eq_mul, id_eq, judgeUtility,
      prior_true, prior_false, ht, hf]
    norm_num

  have full_accuracy :
      senderValue prior fullDisclosure (receiverValue judgeUtility) = 1 := by
    have hob : BayesCorrelated.IsObedient (receiverGame judgeUtility) prior noSignal
        (recommendationRule fullDisclosure) := by
      intro i s r b
      rw [obedienceSlack_recommendationRule, Fintype.sum_bool, prior_true, prior_false]
      cases r <;> cases b <;> norm_num [judgeUtility, fullDisclosure]
    have h := (isObedient_iff_rulePayoff_eq_decisionValue prior judgeUtility fullDisclosure).mp hob
    rw [← decisionValue_eq_senderValue, ← h]
    simp only [rulePayoff, fullDisclosure, expect_pure, id_eq, judgeUtility, ite_true, expect_const]
  refine ⟨fun ω ↦ finMixture_pure_left ω kgSignal, ?_⟩
  rw [kg_accuracy, full_accuracy, senderValue_kgSignal, senderValue_fullDisclosure]
  norm_num

end MathEconLibTest.GameTheory.PersuasionDecisionValue
