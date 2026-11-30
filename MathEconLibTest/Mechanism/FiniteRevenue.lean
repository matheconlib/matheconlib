/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Mechanism
import MathEconLibExamples.Mechanism.FiniteRevenue

import Mathlib.Tactic.NormNum

/-!
# Public finite-revenue contracts and regression controls

The canonical examples exercise the named results; these checks consume that single development
through public imports and independently evaluate its expected payment sums.
-/

open scoped BigOperators
open MathEconLib.Probability MathEconLib.Mechanism
open MathEconLib.Mechanism.Quasilinear.FiniteRevenue

namespace MathEconLibTest.Mechanism.FiniteRevenue

variable {T O : Type*} [Fintype T] [Fintype O]

example (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (balance : ∀ t, (∑ s, flow t s) + exitFlow t = d.pmf t + ∑ s, flow s t)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ) :
    d.expect payment = weightedVirtualSurplus d flow value allocation -
      (∑ t, ∑ s, flow t s * icSlack value allocation payment t s) -
      ∑ t, exitFlow t * truthfulUtility value allocation payment t :=
  revenue_eq_weightedVirtualSurplus_sub_slacks d flow exitFlow balance value allocation payment

example (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (hflow : IsRevenueFlow d flow exitFlow) : (∑ t, exitFlow t) = 1 :=
  hflow.sum_exitFlow d flow exitFlow

example [Nonempty O] (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (hflow : IsRevenueFlow d flow exitFlow) (value : T → O → ℝ)
    (allocation : T → FinDist O) (payment : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    d.expect payment = (∑ t, virtualMax d flow value t) ↔
      ((∀ t s, 0 < flow t s → icSlack value allocation payment t s = 0) ∧
        ∀ t, 0 < exitFlow t → truthfulUtility value allocation payment t = 0) ∧
      ∀ t o, 0 < (allocation t).pmf o →
        weightedVirtualValue d flow value t o = virtualMax d flow value t :=
  revenue_eq_sum_virtualMax_iff d flow exitFlow hflow value allocation payment hIC hIR

example (outside : O) (value : T → O → ℝ) (houtside : ∀ t, value t outside = 0)
    (allocation : T → FinDist O) (payment : T → ℝ) :
    (oneBuyerMechanism outside allocation payment).IsDSICWith
      (fun i θ c d ↦ (oneBuyerEnvironment value).consequenceUtility i θ c ≤
        (oneBuyerEnvironment value).consequenceUtility i θ d) (fun _ ↦ some) ↔
      (∀ t s, 0 ≤ icSlack value allocation payment t s) ∧
        ∀ t, 0 ≤ truthfulUtility value allocation payment t :=
  isDSICWith_iff_nonneg_slacks outside value houtside allocation payment

example [DecidableEq O] (outside : O) (allocation : T → FinDist O) (payment : T → ℝ) :
    (oneBuyerMechanism outside allocation payment).outcome (fun _ ↦ none) =
      FinDist.pure outside := by
  simp only [oneBuyerMechanism, Option.elim_none]
  ext o
  simp only [← FinDist.pmf_eq_coe, FinDist.pure_pmf]
  split_ifs <;> rfl

example (outside : O) (allocation : T → FinDist O) (payment : T → ℝ) :
    (oneBuyerMechanism outside allocation payment).payment () (fun _ ↦ none) = 0 := by
  simp [oneBuyerMechanism, MathEconLib.Mechanism.payment]

example (d : FinDist (Fin 1)) :
    IsRevenueFlow d (adjacentFlow d) adjacentExitFlow := adjacentFlow_isRevenueFlow d

example (d : FinDist (Fin 1)) (value : Fin 1 ↪o ℝ) (quantity payment : Fin 1 → ℝ) :
    d.expect payment = (∑ t, adjacentVirtualWeight d value t * quantity t) -
      (∑ i : Fin 0, strictTail d i.castSucc *
        (value i.succ * quantity i.succ - payment i.succ -
          (value i.succ * quantity i.castSucc - payment i.castSucc))) -
      (value 0 * quantity 0 - payment 0) :=
  revenue_eq_adjacentVirtualSurplus_sub_slacks d value quantity payment

open MathEconLib.Examples.Mechanism.FiniteRevenue

example : typeLaw.expect lotteryPayment = 5 / 3 := lottery_revenue

example : typeLaw.expect attainingPayment = 2 := attaining_revenue

example (allocation : TypeIndex → FinDist Outcome) (payment : TypeIndex → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    typeLaw.expect payment ≤ 2 := revenue_le_two allocation payment hIC hIR

example : (lotteryAllocation 0).expect (weightedVirtualValue typeLaw flow value 0) <
    virtualMax typeLaw flow value 0 := lottery_not_virtualMax

example (o : Outcome) :
    (∀ g, 0 ≤ quantity o g) ∧ quantity o 0 + quantity o 1 ≤ 1 := pure_supply o

example : (value 1 1 - value 0 1) * (value 2 2 - value 0 2) -
    (value 1 2 - value 0 2) * (value 2 1 - value 0 1) = 4 := noncollinear

example : (lotteryAllocation 0).pmf 0 = 0 ∧ (lotteryAllocation 0).pmf 1 = 1 / 2 ∧
    (lotteryAllocation 0).pmf 2 = 1 / 2 := low_lottery_masses

example : (oneBuyerMechanism (0 : Outcome) lotteryAllocation lotteryPayment).IsDSICWith
    comparison (fun _ ↦ some) := lottery_isDSICWith

example (θ : Unit → TypeIndex) (i : Unit) :
    MathEconLib.GameTheory.StrategicGame.Strategy.IsDominant (i := i)
      (G := (oneBuyerMechanism (0 : Outcome) lotteryAllocation lotteryPayment).toStrategicGame
        (oneBuyerEnvironment value).consequenceUtility θ) (some (θ i)) :=
  lottery_isDominant θ i

example : typeLaw.expect (fun t ↦
    (oneBuyerMechanism (0 : Outcome) lotteryAllocation lotteryPayment).revenue
      (fun _ ↦ some t)) = 5 / 3 :=
  (expectedRevenue_eq_expect_payment typeLaw 0 lotteryAllocation lotteryPayment).trans
    lottery_revenue

-- Independent finite-sum cross-checks, in addition to applications of the revenue identities.
example : typeLaw.expect lotteryPayment = 5 / 3 := by
  norm_num [FinDist.expect_eq_sum, typeLaw, FinDist.uniform_pmf, lotteryPayment,
    Fin.sum_univ_three]

example : typeLaw.expect attainingPayment = 2 := by
  norm_num [FinDist.expect_eq_sum, typeLaw, FinDist.uniform_pmf, attainingPayment,
    Fin.sum_univ_three]

namespace Scalar

open ScalarControl

example : law.pmf 1 = 0 ∧ adjacentVirtualWeight law types 1 = -1 ∧
    adjacentVirtualWeight law types 1 * ScalarControl.quantity 1 = -1 / 2 :=
  zero_mass_contribution

example (t : Fin 3) : 0 ≤ ScalarControl.quantity t ∧ ScalarControl.quantity t ≤ 1 :=
  quantity_feasible t

example : law.expect bindingPayment = 3 / 2 := binding_revenue

example : law.expect lowerPayment = 3 / 4 := lower_revenue

example : (∑ t, adjacentVirtualWeight law types t * ScalarControl.quantity t) -
    law.expect lowerPayment = 3 / 4 := nonbinding_gap

example : law.expect bindingPayment = 3 / 2 := by
  norm_num only [FinDist.expect_eq_sum, law_pmf, Fin.sum_univ_succ]
  norm_num [bindingPayment]

example : law.expect lowerPayment = 3 / 4 := by
  norm_num only [FinDist.expect_eq_sum, law_pmf, Fin.sum_univ_succ]
  norm_num [lowerPayment]

end Scalar

end MathEconLibTest.Mechanism.FiniteRevenue
