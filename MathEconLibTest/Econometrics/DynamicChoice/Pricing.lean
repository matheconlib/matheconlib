/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DynamicChoice.TimedRepurchase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A discounted pricing consistency check

A single firm offers prices one and three. Purchase disutility is log price.
Consumers can keep or buy the same holding; both options carry half the next
consumer value. Purchase shares are respectively one half and one quarter.
High-price profit is three quarters, with firm value three halves when its
continuation weight is one half. Repricing is checked at both quotes.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics.DynamicChoice
open MathEconLib.Examples.Econometrics
open scoped NNReal

namespace DynamicPricingCheck

private def cost (_ : Unit) (p : Bool) (_ : Unit) : ℝ := if p then Real.log 3 else 0

private def demand := Repurchase.posted (1 / 2) (fun _ _ : Unit => 1)
  (fun _ : Unit => 0) (fun _ _ : Unit => ()) cost (fun _ => FinDist.pure ())

private def firm : Supply.Primitives Unit Unit Bool (FinDist (Option Unit)) where
  flow _ _ p y := (if p then 3 else 1) * y.pmf (some ())
  kernel _ _ _ _ := 1 / 2
  feasible _ _ := True
  deviation _ _ _ _ := True

private def policy (_ : Unit) := true

private theorem shares (v : Unit × Unit → ℝ) (p : Bool) :
    (demand.response v () p) (some ()) = if p then 1 / 4 else 1 / 2 := by
  change (demand.response v () p).pmf (some ()) = _
  have hp := (Real.exp_pos (1 / 2 * v ((), ()))).ne'
  have he : Real.exp (-Real.log 3 + 1 / 2 * v ((), ())) =
      Real.exp (1 / 2 * v ((), ())) / 3 := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    ring
  simp only [demand, Repurchase.posted, Demand.response, Demand.shares,
    FinDist.finMixture_pure_left, Demand.atQuote, logitRule, logitLaw, FinDist.pmf]
  have hv (h s : Unit) : v (h, s) = v ((), ()) := by cases h; cases s; rfl
  simp only [one_div] at he hp
  cases p <;>
    simp [Repurchase.indices, RepurchaseBellman.expect, cost, Fintype.sum_option, hv, he] <;>
    field_simp <;> ring

-- A one-time price increase changes demand at every supplied continuation value.
example (v : Unit × Unit → ℝ) :
    (demand.response v () true) (some ()) <
      (demand.response v () false) (some ()) := by
  rw [shares, shares]
  norm_num

private theorem supply (v : Unit × Unit → ℝ) :
    Supply.IsEquilibrium firm (demand.response v) policy (fun _ _ => 3 / 2) := by
  refine ⟨fun _ => trivial, ?_, ?_⟩
  · intro i s
    cases i
    cases s
    norm_num [Supply.payoff, Supply.continuation, firm, policy, shares]
  · intro i s p _ _
    cases i
    cases s
    cases p <;> norm_num [Supply.payoff, Supply.continuation, firm, shares]

-- The continuation in the firm's actual equilibrium payoff equals three quarters.
example (v : Unit × Unit → ℝ) :
    Supply.continuation firm (demand.response v) (fun _ _ => 3 / 2) () () true = 3 / 4 := by
  norm_num [Supply.continuation, firm]

private theorem consumer_step (v : Unit × Unit → ℝ) :
    (demand.problem policy).step v ((), ()) =
      1 / 2 * v ((), ()) + Real.log (4 / 3) := by
  have hv (h s : Unit) : v (h, s) = v ((), ()) := by cases h; cases s; rfl
  have hs : (demand.problem policy).step v ((), ()) =
      Real.log (Real.exp (1 / 2 * v ((), ())) +
        Real.exp (-Real.log 3 + 1 / 2 * v ((), ()))) := by
    simp [demand, Demand.problem, Repurchase.posted, Problem.step, Problem.score,
      logitRule, logit, logSum, Repurchase.indices, RepurchaseBellman.expect,
      policy, cost, Fintype.sum_option, hv]
  have he : Real.exp (-Real.log 3 + 1 / 2 * v ((), ())) =
      Real.exp (1 / 2 * v ((), ())) / 3 := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    ring
  rw [hs, he]
  rw [show Real.exp (1 / 2 * v ((), ())) + Real.exp (1 / 2 * v ((), ())) / 3 =
    Real.exp (1 / 2 * v ((), ())) * (4 / 3) by ring]
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]

-- Consumer and firm values satisfy their coupled conditions with nonzero discounting.
private theorem consistent : ∃ v, demand.IsConsistent firm policy (fun _ _ => 3 / 2) v ∧
    0 < (demand.problem policy).future ((), ()) none v := by
  have hb : (demand.problem policy).Bound (1 / 2) := by
    exact Repurchase.products_bound (by intro i; norm_num)
      (fun _ : Unit => 0) (fun _ _ : Unit => ()) (fun i => cost i (policy i))
  obtain ⟨v, hv, hs⟩ := (demand.consistent_iff firm policy (fun _ _ => 3 / 2)
    (q := 1 / 2) (by norm_num) hb).mpr (supply _)
  refine ⟨v, ⟨hv, hs⟩, ?_⟩
  have he := congrFun hv ((), ())
  rw [consumer_step] at he
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  change 0 < 1 / 2 * RepurchaseBellman.expect (fun _ _ : Unit => 1) _ ()
  simp only [RepurchaseBellman.expect, Fintype.sum_unique, one_mul]
  linarith

-- Identical pricing conditions with Poisson opportunities or a fixed delay of log 2.
private def opportunities := Repurchase.timed (fun _ : Unit => FinDist.pure ())
  (fun _ : Unit => 0) (fun _ _ : Unit => ()) cost (fun _ => FinDist.pure ())

example : ∃ v, (opportunities.exponential 1 1).IsConsistent firm policy (fun _ _ => 3 / 2) v ∧
    (opportunities.deterministic 1 (Real.log 2)).IsConsistent firm policy (fun _ _ => 3 / 2) v ∧
    0 < (demand.problem policy).future ((), ()) none v := by
  have he : opportunities.exponential 1 1 = demand := by
    unfold opportunities demand
    rw [Repurchase.exponential_eq_posted _ _ _ _ _ zero_lt_one zero_lt_one]
    have hp : (fun _ j : Unit => (FinDist.pure () : FinDist Unit) j) = fun _ _ => (1 : ℝ) := by
      funext i j
      cases j
      change (FinDist.pure () : FinDist Unit).pmf () = 1
      simp
    rw [hp]
    norm_num
  have hd : Clock.equivalentDelay 1 1 = Real.log 2 := by
    norm_num [Clock.equivalentDelay]
    rw [one_div, Real.log_inv, neg_neg]
  rw [← hd, opportunities.same_demand zero_lt_one zero_lt_one, he]
  obtain ⟨v, hc, hv⟩ := consistent
  exact ⟨v, hc, hc, hv⟩

end DynamicPricingCheck
