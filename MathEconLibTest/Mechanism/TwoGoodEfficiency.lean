/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.TwoGoodEfficiency

/-!
# Checked vector-report allocation and joint supply

Consume the canonical additive two-agent/two-good development. Apply the public feasible-value
criterion at a nonzero profile and check its subtype recovery. Concrete controls cover split
awards, both goods to one agent, ties, negative values, double awards, and feasible suboptimal
selection. No mechanism or valuation development is duplicated here.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.TwoGoodEfficiency

open MathEconLib.Mechanism MathEconLib.Examples.Mechanism.TwoGoodEfficiency

example : DirectMechanism.IsTotalValueMaximizingOn environment mechanism feasible :=
  isTotalValueMaximizingOn

example : DirectMechanism.IsEfficient (environment.restrictOutcomes feasible)
    (mechanism.restrictOutcomes feasible outcome_feasible) := isEfficient_subtype

example (r : Profile (fun _ : Fin 2 ↦ ℝ × ℝ)) (i g : Fin 2) :
    mechanism.outcome r i g = 0 ∨ mechanism.outcome r i g = 1 := outcome_zero_or_one r i g

example (x : Allocation) (hx : x ∈ feasible) : environment.totalValue splitReports x ≤ 7 := by
  have hle :=
    ((DirectMechanism.isTotalValueMaximizingOn_iff _ _ _).mp isTotalValueMaximizingOn
      splitReports).2 x hx
  simpa only [split_totalValue] using hle

example : mechanism.outcome splitReports = fun i g ↦ if i = g then 1 else 0 := split_outcome

example : environment.totalValue splitReports (mechanism.outcome splitReports) = 7 :=
  split_totalValue

example : mechanism.outcome (fun i ↦ if i = 0 then (3, 5) else (1, 2)) =
    fun i _ ↦ if i = 0 then 1 else 0 := both_goods_to_first

example : mechanism.outcome (fun _ ↦ (2, -1)) =
    fun i g ↦ if i = 0 ∧ g = 0 then 1 else 0 := tie_and_negative_outcome

example : mechanism.outcome (fun _ ↦ (-1, -2)) = fun _ _ ↦ 0 := by
  funext i g
  fin_cases i <;> fin_cases g <;> norm_num [mechanism, share, coordinate]

example : mechanism.outcome (fun _ ↦ (0, 0)) = fun i _ ↦ if i = 0 then 1 else 0 := by
  funext i g
  fin_cases i <;> fin_cases g <;> norm_num [mechanism, share, coordinate]

example : (∀ _ _ : Fin 2, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
    (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∉ feasible := double_awards_infeasible

example : (fun _ _ : Fin 2 ↦ (0 : ℝ)) ∈ feasible ∧
    environment.totalValue splitReports (fun _ _ ↦ 0) <
      environment.totalValue splitReports (mechanism.outcome splitReports) :=
  zero_feasible_but_suboptimal

example (M : DirectMechanism (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation)
    (hzero : M.outcome splitReports = fun _ _ ↦ 0) :
    ¬ DirectMechanism.IsTotalValueMaximizingOn environment M feasible :=
  zero_selection_not_maximizing M hzero

end MathEconLib.Tests.Mechanism.TwoGoodEfficiency
