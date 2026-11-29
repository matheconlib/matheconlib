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
# Feasible total-value API and regression checks

Pin the four compatibility statements without strengthening legacy truthful-profile scope.
Consume the canonical single-item and budget-project developments. A vector-report signature
check uses a joint two-good supply set without adding a mechanism or type hierarchy.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.FeasibleEfficiency

open MathEconLib MathEconLib.Mechanism
open MathEconLib.Preferences MathEconLib.Mechanism.Auctions.FirstAndSecondPay

variable {I : Type*} {T : I → Type*} {O : Type*}

example (P : Preference O) (F : Set O) (o : F) :
    o ∈ Choice.maximizers (P.comap Subtype.val) Set.univ ↔
      (o : O) ∈ Choice.maximizers P F := Choice.mem_maximizers_subtype_iff P o

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      ∀ θ, M.outcome θ ∈ F ∧ ∀ o ∈ F, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isTotalValueMaximizingOn_iff E M F

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsTotalValueMaximizingOn E M Set.univ ↔
      DirectMechanism.IsEfficient E M :=
  DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient E M

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O)
    (F : Set O) (h : ∀ r, M.outcome r ∈ F) :
    DirectMechanism.IsTotalValueMaximizingOn E M F ↔
      DirectMechanism.IsEfficient (E.restrictOutcomes F) (M.restrictOutcomes F h) :=
  DirectMechanism.isTotalValueMaximizingOn_iff_isEfficient_subtype E M F h

example [Fintype I] (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) :
    DirectMechanism.IsEfficient E M ↔
      ∀ θ o, E.totalValue θ o ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isEfficient_iff E M

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (r : Profile T) : ((M.restrictOutcomes F h).outcome r : O) = M.outcome r := rfl

example (M : DirectMechanism I T O) (F : Set O) (h : ∀ r, M.outcome r ∈ F)
    (i : I) (r : Profile T) : (M.restrictOutcomes F h).transfer i r = M.transfer i r := rfl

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

/-- Vector reports and joint supply enter as ordinary types and a fixed feasible set. -/
example [Fintype I]
    (E : QuasilinearEnvironment I (fun _ ↦ ℝ × ℝ) (I → Fin 2 → ℝ))
    (M : DirectMechanism I (fun _ ↦ ℝ × ℝ) (I → Fin 2 → ℝ)) :
    DirectMechanism.IsTotalValueMaximizingOn E M
      {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1} ↔
      ∀ θ, ((∀ i g, 0 ≤ M.outcome θ i g) ∧ ∀ g, ∑ i, M.outcome θ i g ≤ 1) ∧
        ∀ x ∈ {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1},
          E.totalValue θ x ≤ E.totalValue θ (M.outcome θ) :=
  DirectMechanism.isTotalValueMaximizingOn_iff E M _

end MathEconLib.Tests.Mechanism.FeasibleEfficiency
