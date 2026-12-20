/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Competition.Cournot.AggregateRegret
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-!
# Two firms and two dates

Total output is two on each date. Net prices are one and three. A regret
budget of one half is compatible with the totals. A guarantee independent
of firm shares requires five halves, attained by the first date alone.
-/

set_option linter.privateModule false

open MathEconLib.Competition.Cournot

#print axioms MathEconLib.Competition.Cournot.exists_allocation_regret_le_iff
#print axioms MathEconLib.Competition.Cournot.forall_allocation_regret_le_iff
#print axioms MathEconLib.Competition.Cournot.attainable_regret_iff

example (ε : ℝ) :
    (∃ q : Fin 2 → Fin 2 → ℝ, Allocates (fun _ => 2) q ∧
      ExternalRegretLE ![3, 5] (fun _ => 1) (fun _ => 0) q ε) ↔ 1 / 2 ≤ ε := by
  rw [exists_allocation_regret_le_iff 2 (by decide) _ _ _ _
    (by norm_num [Fin.sum_univ_two]) (by intro; norm_num)]
  norm_num [fixedGain, Fin.sum_univ_two, max_def]

example (ε : ℝ) :
    (∀ q : Fin 2 → Fin 2 → ℝ, Allocates (fun _ => 2) q →
      ExternalRegretLE ![3, 5] (fun _ => 1) (fun _ => 0) q ε) ↔ 5 / 2 ≤ ε := by
  rw [forall_allocation_regret_le_iff 2 (by decide) _ _ _ _
    (by intro; norm_num) (by intro; norm_num)]
  constructor
  · intro h
    specialize h (some 0)
    norm_num [fixedGain, Fin.sum_univ_two, cutoffOutput, max_def] at h
    exact h
  · intro h
    dsimp only
    intro s
    cases s with
    | none =>
      norm_num [fixedGain, Fin.sum_univ_two, cutoffOutput, max_def]
      linarith
    | some i =>
      fin_cases i <;> norm_num [fixedGain, Fin.sum_univ_two, cutoffOutput, max_def] <;> linarith
