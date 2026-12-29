/-
Copyright (c) 2026 Arthur Freitas Ramos, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Yuanhongde Wang
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.FeasibleEfficiency
public import MathEconLibExamples.Mechanism.SecondPricePivot
public import MathEconLibExamples.Mechanism.TwoGoodPivot
import Mathlib.Tactic.NormNum

/-!
# Groves and Clarke pivot applications and counterexamples

Exercise the public incentive and payment API on two auctions. Two profitable deviations
exhibit the roles of quasilinearity and welfare maximization. The feasible-efficiency examples
also check the two ways an impermissible allocation can enter a welfare comparison.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.Groves

open MathEconLib.Mechanism MathEconLib.Examples.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open scoped NNReal

open SecondPricePivot in
example : auction.IsDSICWith
    (fun i θ c d ↦ environment.consequenceUtility i θ c ≤ environment.consequenceUtility i θ d)
    (fun _ ↦ id) := (isDSICWith_iff_quasilinear auction environment).mpr isDSIC

open SecondPricePivot in
example (b : ℝ≥0) : winner (fun _ ↦ b) = 0 ∧ auction.payment 0 (fun _ ↦ b) = b := by
  rw [SecondPricePivot.payment]
  simp [winner]

open SecondPricePivot in
example : auction.IsNoDeficit := SecondPricePivot.isNoDeficit

open SecondPricePivot in
example (b : ℝ≥0) : winner (fun _ ↦ b) ∉ remainingRecipients 0 ∧
    0 ≤ auction.payment 0 (fun _ ↦ b) := by
  refine ⟨?_, payment_nonneg 0 _⟩
  simp [winner, remainingRecipients]

open SecondPricePivot in
/-- Positive revenue at bids `(2, 1)` rules out strong budget balance. -/
theorem secondPrice_not_isBudgetBalanced : ¬ auction.IsBudgetBalanced := by
  intro h
  have hz := (isBudgetBalanced_iff_revenue_eq_zero auction).mp h
    (fun i ↦ if i = 0 then 2 else 1)
  rw [two_one.2.2.2] at hz
  norm_num at hz

open SecondPricePivot in
example : DirectMechanism.IsDSIC environment (groves environment winner
    (fun _ _ ↦ -1)) :=
  isDSIC_groves _ _ _ Set.univ
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _) winner_maximizes (fun _ _ _ ↦ rfl)

example : DirectMechanism.IsDSIC TwoGoodEfficiency.environment TwoGoodPivot.auction :=
  TwoGoodPivot.isDSIC

section SquaredPayment

open SecondPricePivot

private def squaredUtility (i : Fin 2) (θ : Fin 2 → ℝ≥0) (c : Fin 2 × (Fin 2 → ℝ)) : ℝ :=
  environment.value i θ c.1 - (-c.2 i) ^ 2

private theorem squaredUtility_at (i : Fin 2) (θ r : Fin 2 → ℝ≥0) :
    squaredUtility i θ (auction.toOutcomeGame.outcome r) =
      (if winner r = i then (θ i : ℝ) else 0) -
      (if winner r = i then (r (other i) : ℝ) else 0) ^ 2 := by
  change (if winner r = i then (θ i : ℝ) else 0) - (auction.payment i r) ^ 2 = _
  rw [SecondPricePivot.payment]

private noncomputable def trueBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 3 / 2

private noncomputable def zeroBid : Fin 2 → ℝ≥0 := Function.update trueBids 0 0

private theorem squared_payoffs :
    squaredUtility 0 trueBids (auction.toOutcomeGame.outcome trueBids) = -(1 / 4) ∧
      squaredUtility 0 trueBids (auction.toOutcomeGame.outcome zeroBid) = 0 := by
  simp only [squaredUtility_at]
  norm_num [winner, other, zeroBid, trueBids, Function.update]

example : ¬ auction.IsDSICWith (fun i θ c d ↦ squaredUtility i θ c ≤ squaredUtility i θ d)
    (fun _ ↦ id) := by
  intro h
  have hle := (isDSICWith_iff _ _ _).mp h trueBids 0 zeroBid
  change squaredUtility 0 trueBids (auction.toOutcomeGame.outcome zeroBid) ≤
    squaredUtility 0 trueBids (auction.toOutcomeGame.outcome
      (Function.update zeroBid 0 (trueBids 0))) at hle
  have htruth : Function.update zeroBid 0 (trueBids 0) = trueBids := by
    rw [zeroBid, Function.update_idem, Function.update_eq_self]
  rw [htruth, squared_payoffs.2, squared_payoffs.1] at hle
  norm_num at hle

end SquaredPayment

section InefficientRule

private def binaryValue : QuasilinearEnvironment Unit (fun _ ↦ Bool) Bool :=
  .ofPrivate fun _ t x ↦ if t && x then 1 else 0

/-- The only bidder receives the good exactly when reporting zero. -/
private noncomputable def reverseRule : DirectMechanism Unit (fun _ ↦ Bool) Bool :=
  groves binaryValue (fun r ↦ !(r ())) (fun _ _ ↦ 0)

example : binaryValue.utility reverseRule () (fun _ ↦ true) (fun _ ↦ true) = 0 ∧
    binaryValue.utility reverseRule () (fun _ ↦ true) (fun _ ↦ false) = 1 := by
  norm_num [binaryValue, reverseRule, groves]

example (r : Unit → Bool) : reverseRule.payment () r = 0 := by
  rw [reverseRule, payment_groves]
  simp [QuasilinearEnvironment.welfareExcl]

example : ¬ DirectMechanism.IsTotalValueMaximizingOn binaryValue reverseRule Set.univ := by
  intro h
  have hle := ((DirectMechanism.isTotalValueMaximizingOn_iff _ _ _).mp h (fun _ ↦ true)).2
    true (Set.mem_univ _)
  norm_num [binaryValue, reverseRule, groves] at hle

example : ¬ DirectMechanism.IsDSIC binaryValue reverseRule := by
  intro h
  have hle := h () (fun _ ↦ true) (fun _ ↦ false)
  norm_num [binaryValue, reverseRule, groves] at hle

-- The welfare loss also rules out truthfulness for every own-report-invariant offset.
example (h : Unit → (Unit → Bool) → ℝ)
    (hoff : ∀ i r t, h i (Function.update r i t) = h i r) :
    ¬ DirectMechanism.IsDSIC binaryValue (groves binaryValue (fun r ↦ !(r ())) h) := by
  intro hds
  have hmax := (isDSIC_groves_iff_isMaxOn_range_update binaryValue _ h
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _) hoff).mp hds () (fun _ ↦ true)
  have hle := isMaxOn_iff.mp hmax _ (Set.mem_range_self false)
  norm_num [binaryValue, Function.update] at hle

end InefficientRule

-- Each report decides one project. At two negative reports, switching on both projects
-- raises total value from 6 to 8, but either unilateral switch lowers it to 5.
example :
    let E : QuasilinearEnvironment Bool (fun _ ↦ Bool) (Bool → Bool) :=
      .ofPrivate fun i t x ↦
        if x true = x false then (if x true then 4 else 3) else (if x i = t then 5 else 0)
    DirectMechanism.IsDSIC E (groves E id (fun _ _ ↦ 0)) ∧
      ¬ ∃ F, DirectMechanism.IsTotalValueMaximizingOn E (groves E id (fun _ _ ↦ 0)) F := by
  intro E
  constructor
  · apply (isDSIC_groves_iff_isMaxOn_range_update E id _
      (QuasilinearEnvironment.isPrivateValues_ofPrivate _) (fun _ _ _ ↦ rfl)).mpr
    intro i r
    refine isMaxOn_iff.mpr ?_
    rintro _ ⟨t, rfl⟩
    cases i <;> cases t <;> cases ht : r true <;> cases hf : r false <;>
      norm_num [E, Fintype.sum_bool, Function.update, ht, hf]
  · rintro ⟨F, hmax⟩
    have hle := hmax.totalValue_le (fun _ ↦ false) (hmax.outcome_mem (fun _ ↦ true))
    norm_num [groves, E, Fintype.sum_bool] at hle

open FeasibleEfficiency in
example : ¬ DirectMechanism.IsTotalValueMaximizingOn (Auctions.FirstAndSecondPay.privateValues 1)
    (rule 2) (feasible 1) := rule_two_not_isTotalValueMaximizingOn

example : (∀ _ _ : Fin 2, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
    (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∉ TwoGoodEfficiency.feasible :=
  TwoGoodEfficiency.double_awards_infeasible

end MathEconLib.Tests.Mechanism.Groves
