/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.PigouCompensation
import Mathlib.Tactic.NormNum

/-!
# An emission expansion with a harmed neighbor

Two accounts, zero-emission baseline, expansion yields benefit three and
damage one entirely assigned to the neighbor. The aggregate gain is two,
but a protected minimum of zero makes the expansion infeasible until gross
compensation capacity reaches one. At that threshold both accounts can be
made weakly better off, one strictly so.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.PigouCompensation

open scoped BigOperators
open MathEconLib.Competition.Pigou
open MathEconLib.Competition.Pigou.Compensation

/-- Gross benefit of the emitting firm is three per unit and damage one per unit. -/
def problem : Problem Bool where
  benefit i e := if i then 0 else 3 * e
  damage x := x

/-- The neighbor bears all the damage. -/
def share (i : Bool) : ℝ := if i then 1 else 0

/-- In the expansion, the first account emits one; the baseline emits zero. -/
def emissions (x i : Bool) : ℝ := if x && !i then 1 else 0

/-- The damage shares conserve total damage. -/
theorem shares_total : (∑ i, share i) = 1 := by
  norm_num [share]

/-- Both policies are physically feasible under native nonnegative emissions. -/
theorem feasible (x : Bool) : emissions x ∈ feasibleProfiles Bool := by
  intro i
  cases x <;> cases i <;> norm_num [emissions]

/-- Concrete native account payoffs for the expansion and baseline. -/
theorem account_values :
    account problem share (emissions false) false = 0 ∧
      account problem share (emissions false) true = 0 ∧
      account problem share (emissions true) false = 3 ∧
      account problem share (emissions true) true = -1 := by
  norm_num [account, problem, share, emissions]

/-- Native aggregate welfare rises from zero to two. -/
theorem welfare_values :
    problem.welfare (emissions false) = 0 ∧ problem.welfare (emissions true) = 2 := by
  rw [← account_total problem share _ shares_total, ← account_total problem share _ shares_total]
  norm_num [account, problem, share, emissions]

/-- The exact gross compensation required for the expansion is one. -/
theorem shortfall_expansion : shortfall (account problem share (emissions true)) 0 = 1 := by
  norm_num [shortfall, account, problem, share, emissions]

/-- Protect minimum zero at both accounts: the expansion survives exactly
at gross compensation capacity at least one. -/
theorem expansion_iff (B : ℝ) :
    true ∈ financedPolicies problem share 0 B emissions Set.univ ↔ 1 ≤ B := by
  rw [mem_financedPolicies_iff _ _ _ _ _ _ _ shares_total, shortfall_expansion]
  simp [feasible, welfare_values.2]

/-- The baseline is available at any nonnegative gross compensation budget. -/
theorem baseline_financed (B : ℝ) (hB : 0 ≤ B) :
    false ∈ financedPolicies problem share 0 B emissions Set.univ := by
  refine ⟨Set.mem_univ _, feasible _, 0, ?_, ?_, ?_⟩
  · simp
  · intro i
    cases i <;> norm_num [account, problem, share, emissions]
  · simpa [gross] using hB

/-- Below one, the aggregate-improving policy is excluded by the floor,
leaving the zero-welfare baseline as the only compensated policy. -/
theorem strict_reversal (B : ℝ) (hB : 0 ≤ B) (h : B < 1) :
    financedPolicies problem share 0 B emissions Set.univ = {false} ∧
      problem.welfare (emissions false) < problem.welfare (emissions true) := by
  constructor
  · ext x
    cases x
    · change false ∈ financedPolicies problem share 0 B emissions Set.univ ↔ false = false
      exact ⟨fun _ => rfl, fun _ => baseline_financed B hB⟩
    · change true ∈ financedPolicies problem share 0 B emissions Set.univ ↔ true = false
      rw [expansion_iff B]
      exact iff_of_false (not_le.mpr h) (by decide)
  · rw [welfare_values.1, welfare_values.2]
    norm_num

/-- Once capacity is one, a balanced transfer of one from the emitter to
the neighbor attains the floor and restores the superior physical policy. -/
theorem sharp_transfer :
    Financed (account problem share (emissions true)) 0 1 (fun i => if i then 1 else -1) := by
  norm_num [Financed, gross, account, problem, share, emissions, Bool.forall_bool]

/-- The compensated expansion is an actual native Pareto improvement over
the no-emission baseline at zero transfers. -/
theorem compensated_pareto :
    MathEconLib.Welfare.ParetoImprovement (preferences problem share)
      (emissions false, 0) (emissions true, fun i => if i then 1 else -1) := by
  apply pareto_of_no_harm problem share _ _ _ 1 shares_total
  · have hbase : account problem share (emissions false) = 0 := by
      funext i
      cases i <;> norm_num [account, problem, share, emissions]
    rw [hbase]
    exact sharp_transfer
  · rw [welfare_values.1, welfare_values.2]
    norm_num

end MathEconLibExamples.PigouCompensation
