/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.Efficiency
public import MathEconLib.Mechanism.Auctions.FirstAndSecondPay

/-!
# Feasible single-item total-value maximization

The scalar auction valuation environment values an allocation at type times quantity. The
one-bidder rule awards one unit at nonnegative reports and zero at negative reports. It is a
feasible total-value maximizer at every real profile, including negative and zero values. On the
unrestricted outcome carrier, no rule is efficient: at value one, an extra unit always improves
value.

Awarding two units at nonnegative reports dominates every feasible alternative but is infeasible.
The membership clause rejects this rule. With two bidders, individual unit bounds alone also fail
to enforce supply; the feasible set includes the joint sum constraint. These are allocation-value
claims only. Transfers are zero data, without any incentive or participation conclusion.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.FeasibleEfficiency

open MathEconLib.Mechanism MathEconLib.Mechanism.Auctions.FirstAndSecondPay

/-- Divisible single-item feasibility includes total supply, not just individual bounds. -/
def feasible (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem feasible_one_iff (x : Fin 1 → ℝ) :
    x ∈ feasible 1 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp [feasible, Fin.forall_fin_one]

/-- A report selects quantity `k` if nonnegative, and zero otherwise. -/
noncomputable def rule (k : ℝ) : DirectMechanism (Fin 1) (fun _ ↦ ℝ) (Fin 1 → ℝ) where
  outcome r _ := if 0 ≤ r 0 then k else 0
  transfer _ _ := 0

/-- The existing scalar auction environment reduces to value times quantity for one bidder. -/
theorem totalValue_one (θ x : Fin 1 → ℝ) :
    (privateValues 1).totalValue θ x = θ 0 * x 0 := by
  simp [QuasilinearEnvironment.totalValue, privateValues, QuasilinearEnvironment.ofPrivate]

/-- The unit rule is feasible at every real report. -/
theorem rule_one_feasible (r : Fin 1 → ℝ) : (rule 1).outcome r ∈ feasible 1 := by
  rw [feasible_one_iff]
  by_cases h : 0 ≤ r 0 <;> simp [rule, h]

/-- A feasible maximizer for every real value; the negative-value case selects zero. -/
theorem rule_one_isTotalValueMaximizingOn :
    DirectMechanism.IsTotalValueMaximizingOn (privateValues 1) (rule 1) (feasible 1) := by
  rw [DirectMechanism.isTotalValueMaximizingOn_iff]
  intro θ
  refine ⟨rule_one_feasible θ, ?_⟩
  intro x hx
  rw [feasible_one_iff] at hx
  rw [totalValue_one, totalValue_one]
  by_cases h : 0 ≤ θ 0
  · simpa [rule, h] using mul_le_mul_of_nonneg_left hx.2 h
  · simpa [rule, h] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1

/-- Apply subtype compatibility to obtain the original efficiency predicate on feasible outcomes. -/
theorem rule_one_isEfficient_subtype :
    DirectMechanism.IsEfficient ((privateValues 1).restrictOutcomes (feasible 1))
      ((rule 1).restrictOutcomes (feasible 1) rule_one_feasible) :=
  (DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype
    (privateValues 1) (rule 1) (feasible 1) rule_one_feasible).mp
      rule_one_isTotalValueMaximizingOn

/-- A concrete nonzero allocation is selected at value one. -/
theorem rule_one_at_one : (rule 1).outcome (fun _ ↦ 1) 0 = 1 := by
  norm_num [rule]

/-- At value one, unrestricted allocations always admit a strictly better alternative. -/
theorem unrestricted_improvement (x : Fin 1 → ℝ) :
    (privateValues 1).totalValue (fun _ ↦ 1) x <
      (privateValues 1).totalValue (fun _ ↦ 1) (fun i ↦ x i + 1) := by
  rw [totalValue_one, totalValue_one]
  simp

/-- No selection rule can satisfy the unrestricted legacy criterion for this environment. -/
theorem not_isEfficient (M : DirectMechanism (Fin 1) (fun _ ↦ ℝ) (Fin 1 → ℝ)) :
    ¬ DirectMechanism.IsEfficient (privateValues 1) M := by
  intro h
  have hle := (DirectMechanism.isEfficient_iff _ _).mp h (fun _ ↦ 1)
    (fun i ↦ M.outcome (fun _ ↦ 1) i + 1)
  exact (not_le_of_gt (unrestricted_improvement (M.outcome (fun _ ↦ 1)))) hle

/-- Universal-set recovery reproduces the same unrestricted obstruction. -/
theorem not_isTotalValueMaximizingOn_univ
    (M : DirectMechanism (Fin 1) (fun _ ↦ ℝ) (Fin 1 → ℝ)) :
    ¬ DirectMechanism.IsTotalValueMaximizingOn (privateValues 1) M Set.univ :=
  fun h ↦ not_isEfficient M
    ((DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient _ _).mp h)

/-- Over-allocation can satisfy every feasible comparison inequality, at every real profile. -/
theorem rule_two_dominates_feasible (θ x : Fin 1 → ℝ) (hx : x ∈ feasible 1) :
    (privateValues 1).totalValue θ x ≤ (privateValues 1).totalValue θ ((rule 2).outcome θ) := by
  rw [feasible_one_iff] at hx
  rw [totalValue_one, totalValue_one]
  by_cases h : 0 ≤ θ 0
  · change θ 0 * x 0 ≤ θ 0 * (if 0 ≤ θ 0 then 2 else 0)
    rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (hx.2.trans (by norm_num)) h
  · simpa [rule, h] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hx.1

/-- At value one, the two-unit rule selects an infeasible outcome. -/
theorem rule_two_infeasible : (rule 2).outcome (fun _ ↦ 1) ∉ feasible 1 := by
  norm_num [feasible_one_iff, rule]

/-- At value one, the infeasible selection strictly beats every feasible alternative. -/
theorem rule_two_strictly_better_at_one (x : Fin 1 → ℝ) (hx : x ∈ feasible 1) :
    (privateValues 1).totalValue (fun _ ↦ 1) x <
      (privateValues 1).totalValue (fun _ ↦ 1) ((rule 2).outcome (fun _ ↦ 1)) := by
  rw [totalValue_one, totalValue_one]
  have hx1 := ((feasible_one_iff x).mp hx).2
  simpa [rule] using hx1.trans_lt (by norm_num : (1 : ℝ) < 2)

/-- Membership rejects the two-unit rule despite its feasible comparison inequalities. -/
theorem rule_two_not_isTotalValueMaximizingOn :
    ¬ DirectMechanism.IsTotalValueMaximizingOn (privateValues 1) (rule 2) (feasible 1) := by
  intro h
  exact rule_two_infeasible
    (((DirectMechanism.isTotalValueMaximizingOn_iff _ _ _).mp h (fun _ ↦ 1)).1)

/-- Awarding one unit to each bidder respects individual bounds but violates total supply. -/
theorem two_awards_violate_supply :
    (∀ _ : Fin 2, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧ (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ feasible 2 := by
  norm_num [feasible]

end MathEconLib.Examples.Mechanism.FeasibleEfficiency
