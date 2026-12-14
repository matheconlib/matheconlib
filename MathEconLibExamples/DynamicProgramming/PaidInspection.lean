/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# When is an equipment inspection worth buying?

Before deciding whether to replace a machine, the operator can buy a noisy inspection.
Replacement costs 4; continuing with a faulty machine costs 10. The machine is faulty
with prior probability one half. At inspection accuracy 4/5 the optimal rule replaces
on an alarm and keeps the machine otherwise. Its expected cost before the inspection
fee is 3, compared with 4 without inspection. At accuracy 1/2 the report adds no value.

This is a one-period decision example, not a model of stochastic Bellman dynamics.
-/

@[expose] public section

namespace MathEconLib.Examples.DynamicProgramming.PaidInspection

open MathEconLib.Probability
open scoped BigOperators

/-- `true` denotes a faulty machine. -/
noncomputable def prior : FinDist Bool :=
  ⟨fun _ => (1 : ℝ) / 2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩

/-- The report equals the true condition with probability `p` in either condition. -/
noncomputable def report (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (faulty : Bool) : FinDist Bool :=
  ⟨fun alarm => if alarm = faulty then p else 1 - p,
    (fun alarm => by
      change 0 ≤ if alarm = faulty then p else 1 - p
      split <;> linarith),
    by
      rw [Fintype.sum_bool]
      cases faulty <;> simp⟩

private theorem prior_pmf (faulty : Bool) : prior faulty = 1 / 2 := rfl

private theorem report_pmf (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (faulty alarm : Bool) :
    (report p h₀ h₁ faulty) alarm = if alarm = faulty then p else 1 - p := rfl

/-- `true` as an action denotes replacement. -/
def loss (faulty replace : Bool) : ℝ :=
  if replace then 4 else if faulty then 10 else 0

/-- Expected cost of acting without seeing a report. -/
noncomputable def blindCost (replace : Bool) : ℝ :=
  ∑ faulty : Bool, prior.pmf faulty * loss faulty replace

/-- Expected cost of a report-contingent policy, before paying the inspection fee. -/
noncomputable def inspectionCost (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (policy : Bool → Bool) : ℝ :=
  ∑ faulty : Bool, prior.pmf faulty *
    ∑ alarm : Bool, (report p h₀ h₁ faulty).pmf alarm * loss faulty (policy alarm)

private theorem blindCosts : blindCost true = 4 ∧ blindCost false = 5 := by
  norm_num [blindCost, prior_pmf, loss, Fintype.sum_bool]

/-- Replacement minimizes cost without an inspection. -/
theorem blind_replace_optimal (a : Bool) : blindCost true ≤ blindCost a := by
  cases a <;> norm_num [blindCosts.1, blindCosts.2]

private theorem costEighty (policy : Bool → Bool) :
    inspectionCost (4 / 5) (by norm_num) (by norm_num) policy =
      (if policy false then 2 else 1) + (if policy true then 2 else 4) := by
  cases hf : policy false <;> cases ht : policy true <;>
    norm_num [inspectionCost, prior_pmf, report_pmf, loss, Fintype.sum_bool, hf, ht]

/-- The alarm rule costs 3 before the fee and beats every other contingent rule. -/
theorem alarm_policy_optimal (policy : Bool → Bool) :
    inspectionCost (4 / 5) (by norm_num) (by norm_num) id = 3 ∧
      3 ≤ inspectionCost (4 / 5) (by norm_num) (by norm_num) policy := by
  constructor
  · norm_num [costEighty, id]
  · rw [costEighty]
    cases policy false <;> cases policy true <;> norm_num

/-- Some inspection policy strictly beats optimal blind action exactly below fee 1. -/
theorem buy_inspection_iff (fee : ℝ) :
    (∃ policy : Bool → Bool,
      fee + inspectionCost (4 / 5) (by norm_num) (by norm_num) policy < blindCost true) ↔
      fee < 1 := by
  rw [blindCosts.1]
  constructor
  · rintro ⟨policy, h⟩
    linarith [(alarm_policy_optimal policy).2]
  · intro h
    refine ⟨id, ?_⟩
    rw [(alarm_policy_optimal id).1]
    linarith

/-- At the reservation fee, the optimal inspection policy ties blind replacement. -/
theorem inspection_ties_at_one :
    1 + inspectionCost (4 / 5) (by norm_num) (by norm_num) id = blindCost true := by
  rw [(alarm_policy_optimal id).1, blindCosts.1]
  norm_num

private theorem costHalf (policy : Bool → Bool) :
    inspectionCost (1 / 2) (by norm_num) (by norm_num) policy =
      (blindCost (policy false) + blindCost (policy true)) / 2 := by
  cases hf : policy false <;> cases ht : policy true <;>
    norm_num [inspectionCost, blindCost, prior_pmf, report_pmf, loss, Fintype.sum_bool, hf, ht]

/-- An uninformative report never improves the optimized cost before its fee. -/
theorem uninformative_no_gain (policy : Bool → Bool) :
    blindCost true ≤ inspectionCost (1 / 2) (by norm_num) (by norm_num) policy := by
  rw [costHalf]
  linarith [blind_replace_optimal (policy false), blind_replace_optimal (policy true)]

/-- Ignoring an uninformative report attains the blind optimum. -/
theorem uninformative_attains :
    inspectionCost (1 / 2) (by norm_num) (by norm_num) (fun _ => true) = blindCost true := by
  rw [costHalf, blindCosts.1]
  norm_num

end MathEconLib.Examples.DynamicProgramming.PaidInspection
