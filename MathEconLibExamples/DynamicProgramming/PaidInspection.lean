/-
Copyright (c) 2026 Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Bo Cowgill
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
fee is 3, compared with 4 without inspection. At any accuracy between 2/5 and 3/5,
inclusive, blind replacement is as good as the best inspection policy before its fee.
Below 2/5, reversing the report is optimal and gives a strictly positive gross value.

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

private theorem inspectionCost_eq_reportCosts (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (policy : Bool → Bool) :
    inspectionCost p h₀ h₁ policy =
      (if policy false then 2 else 5 * (1 - p)) + (if policy true then 2 else 5 * p) := by
  cases hf : policy false <;> cases ht : policy true <;>
    norm_num [inspectionCost, prior_pmf, report_pmf, loss, Fintype.sum_bool, hf, ht] <;>
    linarith

private theorem costEighty (policy : Bool → Bool) :
    inspectionCost (4 / 5) (by norm_num) (by norm_num) policy =
      (if policy false then 2 else 1) + (if policy true then 2 else 4) := by
  cases hf : policy false <;> cases ht : policy true <;>
    norm_num [inspectionCost_eq_reportCosts, hf, ht]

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
    norm_num [inspectionCost_eq_reportCosts, blindCosts.1, blindCosts.2, hf, ht]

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

/-- The minimum before-fee cost is attained among the deterministic report rules. -/
theorem isLeast_inspectionCost (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsLeast (Set.range (inspectionCost p h₀ h₁)) (min 4 (min (7 - 5 * p) (2 + 5 * p))) := by
  constructor
  · rcases min_choice (4 : ℝ) (min (7 - 5 * p) (2 + 5 * p)) with h | h
    · refine ⟨fun _ ↦ true, ?_⟩
      norm_num [inspectionCost_eq_reportCosts, h]
    · rw [h]
      rcases min_choice (7 - 5 * p) (2 + 5 * p) with h' | h'
      · refine ⟨id, ?_⟩
        norm_num [inspectionCost_eq_reportCosts, h']
        linarith
      · refine ⟨fun alarm ↦ !alarm, ?_⟩
        norm_num [inspectionCost_eq_reportCosts, h']
  · rintro _ ⟨policy, rfl⟩
    have hReplace := min_le_left (4 : ℝ) (min (7 - 5 * p) (2 + 5 * p))
    have hReact := min_le_right (4 : ℝ) (min (7 - 5 * p) (2 + 5 * p))
    have hFollow := hReact.trans (min_le_left (7 - 5 * p) (2 + 5 * p))
    have hReverse := hReact.trans (min_le_right (7 - 5 * p) (2 + 5 * p))
    rw [inspectionCost_eq_reportCosts]
    cases policy false <;> cases policy true <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [hReplace, hFollow, hReverse]

/-- The inspection strictly improves on blind replacement when its fee is below the
expected cost saving. -/
theorem buy_inspection_iff_fee_lt_reservation (p fee : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (∃ policy : Bool → Bool, fee + inspectionCost p h₀ h₁ policy < blindCost true) ↔
      fee < 4 - min 4 (min (7 - 5 * p) (2 + 5 * p)) := by
  rw [blindCosts.1]
  have h := isLeast_inspectionCost p h₀ h₁
  constructor
  · rintro ⟨policy, hpolicy⟩
    have hbound := h.2 (Set.mem_range_self policy)
    linarith
  · intro hfee
    obtain ⟨policy, hpolicy⟩ := h.1
    exact ⟨policy, by linarith⟩

/-- A free inspection improves on blind replacement precisely outside the closed interval
from 2/5 to 3/5. -/
theorem free_inspection_improves_iff (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (∃ policy : Bool → Bool, inspectionCost p h₀ h₁ policy < blindCost true) ↔
      p < 2 / 5 ∨ 3 / 5 < p := by
  calc
    _ ↔ 7 - 5 * p < 4 ∨ 2 + 5 * p < 4 := by
      simpa only [zero_add, sub_pos, min_lt_iff, lt_irrefl, false_or] using
        buy_inspection_iff_fee_lt_reservation p 0 h₀ h₁
    _ ↔ _ := by
      rw [or_comm]
      exact or_congr (by constructor <;> intro h <;> linarith)
        (by constructor <;> intro h <;> linarith)

/-- Replacing on reassurance and keeping on an alarm minimizes cost at accuracy at most 2/5. -/
theorem reverse_policy_optimal (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hp : p ≤ 2 / 5)
    (policy : Bool → Bool) :
    inspectionCost p h₀ h₁ (fun alarm ↦ !alarm) ≤ inspectionCost p h₀ h₁ policy := by
  have hinner : min (7 - 5 * p) (2 + 5 * p) = 2 + 5 * p := min_eq_right (by linarith)
  have houter : min (4 : ℝ) (2 + 5 * p) = 2 + 5 * p := min_eq_right (by linarith)
  calc
    inspectionCost p h₀ h₁ (fun alarm ↦ !alarm) = 2 + 5 * p := by
      norm_num [inspectionCost_eq_reportCosts]
    _ = min 4 (min (7 - 5 * p) (2 + 5 * p)) := by rw [hinner, houter]
    _ ≤ inspectionCost p h₀ h₁ policy :=
      (isLeast_inspectionCost p h₀ h₁).2 (Set.mem_range_self policy)

end MathEconLib.Examples.DynamicProgramming.PaidInspection
