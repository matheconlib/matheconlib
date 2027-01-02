/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Competition.Cournot.CostPooling
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Even heterogeneous convex costs cannot explain away variable output

Two firms face inverse demand 6 − Q on both dates. Aggregate quantities two
and four force a minimum cumulative regret bound of one.
-/

set_option linter.privateModule false

open MathEconLib.Competition.Cournot

#print axioms MathEconLib.Competition.Cournot.exists_convex_cost_iff_linear
#print axioms MathEconLib.Competition.Cournot.exists_convex_cost_iff_cuts

example (ε : ℝ) :
    (∃ (C : Fin 2 → ℝ → ℝ) (q : Fin 2 → Fin 2 → ℝ),
      (∀ t i, 0 ≤ q t i) ∧ (∀ t, ∑ i, q t i = (![2, 4] : Fin 2 → ℝ) t) ∧
      (∀ i, ConvexOn ℝ (Set.Ici 0) (C i)) ∧ (∀ i, MonotoneOn (C i) (Set.Ici 0)) ∧
      CostRegretLE (fun _ => 6) 1 C q ε) ↔ 1 ≤ ε := by
  rw [exists_convex_cost_iff_cuts 2 (by decide) _ _ (by norm_num) _
    (by intro i; fin_cases i <;> norm_num)]
  dsimp only
  constructor
  · intro H
    specialize H 1 zero_le_one le_rfl
    norm_num [Fin.sum_univ_two] at H
    exact H
  · intro h d hd hu
    norm_num [Fin.sum_univ_two]
    nlinarith [sq_nonneg (1 - d)]
