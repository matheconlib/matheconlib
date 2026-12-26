/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Competition.Cournot.CostFit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Variable production at fixed demand

With two firms, inverse demand `6 - Q`, and market output two and four,
even the best joint choice of cost and shares cannot beat cumulative regret
one. The fitted cost is three halves.
-/

set_option linter.privateModule false

open MathEconLib.Competition.Cournot

#print axioms MathEconLib.Competition.Cournot.fixedGain_fittedCost
#print axioms MathEconLib.Competition.Cournot.exists_cost_allocation_regret_le_iff
#print axioms MathEconLib.Competition.Cournot.cost_eq_fittedCost_of_regret_le
#print axioms MathEconLib.Competition.Cournot.exists_cost_allocation_regret_le_iff_variance

example : fittedCost ![4, 2] (fun _ => 1) ![1, 2] = 3 / 2 := by
  norm_num [fittedCost, Fin.sum_univ_two, max_def]

example (ε : ℝ) :
    (∃ k : ℝ, 0 ≤ k ∧ ∃ q : Fin 2 → Fin 2 → ℝ, Allocates ![2, 4] q ∧
      ExternalRegretLE (fun _ => 6) (fun _ => 1) (fun _ => k) q ε) ↔ 1 ≤ ε := by
  rw [exists_cost_allocation_regret_le_iff 2 (by decide) _ _ _
    (by norm_num [Fin.sum_univ_two]) (by intro i; fin_cases i <;> norm_num)]
  norm_num [fittedCost, fixedGain, Fin.sum_univ_two, max_def]
