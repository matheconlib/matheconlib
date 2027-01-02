/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Competition.Cournot.MultiMarket
import Mathlib.Tactic

/-!
# A coupled two-market Cournot example

Firm 0 can serve both markets; firm 1 can serve only market 0. Inverse demands are `7 - Q₀`
and `6 - Q₁`. The costs of total firm output are `C₀(s) = s²` and `C₁(s) = 2s²`.
Thus firm 0's supply choices in the two markets interact through its production cost.

The profile `q₀ = (1,1)`, `q₁ = (1,0)` globally maximizes the shared potential. The shared
potential theorem, rather than a second best-response argument, certifies Nash equilibrium.
Prices are `(5,5)`, and firm profits are `(6,3)`. A sum-of-squares identity certifies the
global comparison for every feasible profile; no general existence theorem is used.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.Cournot.MultiMarket

open MathEconLib.Competition.Cournot.MultiMarket

/-- Both firms share market 0, and only firm 0 accesses market 1. -/
def access (i m : Fin 2) : Prop := i = 0 ∨ m = 0

/-- Market-specific demand intercepts. -/
def intercept (m : Fin 2) : ℝ := if m = 0 then 7 else 6

/-- Both markets have a strictly positive demand slope. -/
def slope (_ : Fin 2) : ℝ := 1

/-- Costs depend on total firm output, rather than separate outputs in each market. -/
def cost (i : Fin 2) (s : ℝ) : ℝ := if i = 0 then s ^ 2 else 2 * s ^ 2

/-- The candidate respects nonnegativity and the missing firm-market link. -/
def equilibrium (i : Fin 2) : Action access i :=
  ⟨if i = 0 then ![1, 1] else ![1, 0], by
    fin_cases i <;> norm_num [access, Fin.forall_fin_two]⟩

/-- The potential gap is a sum of nonnegative squares, including cross-market cost coupling. -/
theorem potential_gap (r : ∀ i, Action access i) :
    potential intercept slope cost (fun i ↦ (equilibrium i).val) -
        potential intercept slope cost (fun i ↦ (r i).val) =
      ((r 0).val 0 + (r 0).val 1 - 2) ^ 2 + ((r 0).val 1 - 1) ^ 2 +
        ((r 0).val 0 + (r 1).val 0 - 2) ^ 2 / 2 +
        ((r 0).val 0 - 1) ^ 2 / 2 + 5 * ((r 1).val 0 - 1) ^ 2 / 2 := by
  have hw : (r 1).val 1 = 0 := (r 1).property.2 1 (by norm_num [access])
  norm_num [potential, marketTotal, firmTotal, Fin.sum_univ_two,
    intercept, slope, cost, equilibrium, hw]
  ring

/-- The displayed profile is a feasible global potential maximizer. -/
theorem maximizes_potential (r : ∀ i, Action access i) :
    potential intercept slope cost (fun i ↦ (r i).val) ≤
      potential intercept slope cost (fun i ↦ (equilibrium i).val) := by
  apply sub_nonneg.mp
  rw [potential_gap]
  positivity

/-- Nash equilibrium follows directly from the reusable exact-potential contract. -/
theorem equilibrium_isNash : (game access intercept slope cost).IsNash equilibrium :=
  isNash_of_maximizes_potential access intercept slope cost equilibrium maximizes_potential

/-- Quantities, prices, profits, and potential at the coupled equilibrium. -/
theorem equilibrium_values :
    marketTotal (fun i ↦ (equilibrium i).val) 0 = 2 ∧
    marketTotal (fun i ↦ (equilibrium i).val) 1 = 1 ∧
    (∀ m, intercept m - slope m * marketTotal (fun i ↦ (equilibrium i).val) m = 5) ∧
    (game access intercept slope cost).payoff 0 equilibrium = 6 ∧
    (game access intercept slope cost).payoff 1 equilibrium = 3 ∧
    potential intercept slope cost (fun i ↦ (equilibrium i).val) = 10 := by
  norm_num [game, profit, potential, marketTotal, firmTotal, Fin.sum_univ_two,
    Fin.forall_fin_two, intercept, slope, cost, equilibrium]

/-- More output in market 1 raises the cost increment from adding a unit in market 0. -/
theorem cost_couples_markets :
    cost 0 (2 + 1) - cost 0 (1 + 1) = 5 ∧
      cost 0 (2 + 0) - cost 0 (1 + 0) = 3 := by
  norm_num [cost]

/-- A feasible unilateral increase in market 0, holding market 1 output fixed. -/
def increasedOutput : Action access 0 :=
  ⟨![2, 1], by norm_num [access, Fin.forall_fin_two]⟩

/-- The concrete coupled deviation changes both profit and potential by exactly `-2`. -/
theorem deviation_values :
    (game access intercept slope cost).payoff 0
        (Function.update equilibrium 0 increasedOutput) -
      (game access intercept slope cost).payoff 0 equilibrium = -2 ∧
    potential intercept slope cost
        (fun i ↦ (Function.update equilibrium 0 increasedOutput i).val) -
      potential intercept slope cost (fun i ↦ (equilibrium i).val) = -2 := by
  constructor
  · norm_num [game, profit, marketTotal, firmTotal, Fin.sum_univ_two,
      intercept, slope, cost, equilibrium, increasedOutput, Function.update]
  · rw [potential_action_update_sub]
    norm_num [game, profit, marketTotal, firmTotal, Fin.sum_univ_two,
      intercept, slope, cost, equilibrium, increasedOutput, Function.update]

end MathEconLibExamples.Competition.Cournot.MultiMarket
