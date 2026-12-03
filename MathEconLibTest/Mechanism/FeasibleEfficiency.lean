/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.FeasibleEfficiency
public import MathEconLibExamples.Choice.BudgetProject

/-!
# Feasible total-value regression checks

Use the canonical single-item and budget-project examples to test feasibility and maximization.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.FeasibleEfficiency

open MathEconLib MathEconLib.Mechanism
open MathEconLib.Preferences MathEconLib.Mechanism.Auctions.FirstAndSecondPay

open MathEconLib.Examples.Mechanism.FeasibleEfficiency

example : DirectMechanism.IsTotalValueMaximizingOn (privateValues 1) (rule 1) (feasible 1) :=
  rule_one_isTotalValueMaximizingOn

example : DirectMechanism.IsEfficient ((privateValues 1).restrictOutcomes (feasible 1))
    ((rule 1).restrictOutcomes (feasible 1) rule_one_feasible) := rule_one_isEfficient_subtype

example : (rule 1).outcome (fun _ ↦ (-1 : ℝ)) 0 = 0 ∧
    (rule 1).outcome (fun _ ↦ 0) 0 = 1 ∧ (rule 1).outcome (fun _ ↦ 1) 0 = 1 := by
  norm_num [rule]

example (M : DirectMechanism (Fin 1) (fun _ ↦ ℝ) (Fin 1 → ℝ)) :
    ¬ DirectMechanism.IsEfficient (privateValues 1) M := not_isEfficient M

example (θ x : Fin 1 → ℝ) (hx : x ∈ feasible 1) :
    (privateValues 1).totalValue θ x ≤ (privateValues 1).totalValue θ ((rule 2).outcome θ) :=
  rule_two_dominates_feasible θ x hx

example (x : Fin 1 → ℝ) (hx : x ∈ feasible 1) :
    (privateValues 1).totalValue (fun _ ↦ 1) x <
      (privateValues 1).totalValue (fun _ ↦ 1) ((rule 2).outcome (fun _ ↦ 1)) :=
  rule_two_strictly_better_at_one x hx

example : ¬ DirectMechanism.IsTotalValueMaximizingOn (privateValues 1) (rule 2) (feasible 1) :=
  rule_two_not_isTotalValueMaximizingOn

example : (∀ _ : Fin 2, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ feasible 2 := two_awards_violate_supply

open MathEconLib.Examples.Choice.BudgetProject

example : (⟨Project.small, small_maximizes.1⟩ : feasible) ∈
    Choice.maximizers ((Preference.ofUtility value).comap Subtype.val) Set.univ :=
  small_maximizes_subtype

end MathEconLib.Tests.Mechanism.FeasibleEfficiency
