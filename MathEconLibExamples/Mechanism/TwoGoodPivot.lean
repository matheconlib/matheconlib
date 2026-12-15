/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Groves
public import MathEconLibExamples.Mechanism.TwoGoodEfficiency

/-!
# Clarke pivot for two additive goods

Use the two-good allocation rule and feasible supply constraints of `TwoGoodEfficiency`.
Replacing one agent's two reported values by zero makes total reported value exactly the
opponent's welfare at every allocation. Running the original maximizer at this modified profile
therefore supplies the pivot counterfactual, including for negative reports and tied values.

At reports `(3, 1)` and `(1, 4)`, each agent receives one good and pays one for the value the
other agent forgoes. Both the dominant-strategy theorem and the payment calculation use that
same mechanism.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.TwoGoodPivot

open MathEconLib.Mechanism TwoGoodEfficiency
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

/-- Compute a counterfactual allocation with both of agent `i`'s reported values set to zero. -/
noncomputable def counterfactual (i : Fin 2) (r : Fin 2 → ℝ × ℝ) : Allocation :=
  mechanism.outcome (Function.update r i (0, 0))

/-- At the zero report the total objective equals the original opponents' objective pointwise. -/
theorem totalValue_zero_report (i : Fin 2) (r : Fin 2 → ℝ × ℝ) (x : Allocation) :
    environment.totalValue (Function.update r i (0, 0)) x = environment.welfareExcl i r x := by
  rw [← environment.value_add_welfareExcl i,
    environment.welfareExcl_update (QuasilinearEnvironment.isPrivateValues_ofPrivate _)]
  have hz : environment.value i (Function.update r i (0, 0)) x = 0 := by
    simp [environment, coordinate]
  rw [hz, zero_add]

theorem counterfactual_maximizes (i : Fin 2) (r : Fin 2 → ℝ × ℝ) :
    counterfactual i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (environment.welfareExcl i r)) feasible := by
  have h := (DirectMechanism.isTotalValueMaximizingOn_iff _ _ _).mp isTotalValueMaximizingOn
    (Function.update r i (0, 0))
  refine ⟨h.1, fun x hx ↦ ?_⟩
  change environment.welfareExcl i r x ≤ environment.welfareExcl i r (counterfactual i r)
  simpa only [totalValue_zero_report, counterfactual] using h.2 x hx

/-- Charge each bidder the externality they impose on the other bidder across both goods. -/
noncomputable def auction : DirectMechanism (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation :=
  clarkePivot environment mechanism.outcome counterfactual

/-- Bidders can report arbitrary real value vectors, including negative coordinates. -/
theorem isDSIC : DirectMechanism.IsDSIC environment auction :=
  isDSIC_clarkePivot environment mechanism.outcome counterfactual
    feasible (fun _ ↦ feasible) (QuasilinearEnvironment.isPrivateValues_ofPrivate _)
    isTotalValueMaximizingOn counterfactual_maximizes

/-- Each bidder pays one for the allocation in `TwoGoodEfficiency.split_totalValue`,
which proves its total value is seven. The two payments give revenue two. -/
theorem split_payments :
    auction.payment 0 splitReports = 1 ∧ auction.payment 1 splitReports = 1 ∧
      auction.revenue splitReports = 2 := by
  simp only [MathEconLib.Mechanism.revenue_eq_sum_payment, Fin.sum_univ_succ, auction,
    payment_clarkePivot]
  norm_num [QuasilinearEnvironment.welfareExcl,
    Fin.sum_univ_succ, Finset.univ_fin2, environment, counterfactual, mechanism,
    share, coordinate, splitReports, Function.update]

end MathEconLib.Examples.Mechanism.TwoGoodPivot
