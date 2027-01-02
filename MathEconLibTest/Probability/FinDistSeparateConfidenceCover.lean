/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-!
# Separate failure budgets through the public import

Pin the criterion with separate failure budgets, its finite check, and the examples that
separate it from the average criterion.
-/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Probability.FinDist.ConfidenceCover

variable {Z : Type*} [Fintype Z]

example (p q : FinDist Z) (x : Z → unitInterval) (α₁ α₂ : ℝ) :
    (∃ D : Z → FinDist (Fin 3), wideFraction D = x ∧ leftFailure p D ≤ α₁ ∧
        rightFailure q D ≤ α₂) ↔
      ∀ l ∈ Set.Icc (0 : ℝ) 1, weightedError p q x l ≤ l * α₁ + (1 - l) * α₂ :=
  separate_coverage_iff p q x α₁ α₂

example (p q : FinDist Z) (x : Z → unitInterval) (α₁ α₂ : ℝ) :
    (∃ D : Z → FinDist (Fin 3), wideFraction D = x ∧ leftFailure p D ≤ α₁ ∧
        rightFailure q D ≤ α₂) ↔
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ ∀ z, 0 < p.pmf z + q.pmf z →
        weightedError p q x (q.pmf z / (p.pmf z + q.pmf z)) ≤
          q.pmf z / (p.pmf z + q.pmf z) * α₁ + (1 - q.pmf z / (p.pmf z + q.pmf z)) * α₂ :=
  separate_coverage_iff_breakpoints p q x α₁ α₂

/-- At equal budgets of 30%, the average criterion is met but no region meets both budgets. -/
example :
    (∃ D : Fin 2 → FinDist (Fin 3), wideFraction D = 0 ∧ meanFailure pC qC D ≤ 3 / 10) ∧
    ¬ ∃ D : Fin 2 → FinDist (Fin 3), wideFraction D = 0 ∧ leftFailure pC D ≤ 3 / 10 ∧
      rightFailure qC D ≤ 3 / 10 := by
  rw [(separate_budget_example _).1, (separate_budget_example _).2]
  norm_num

/-- At budgets of 25%, average coverage allows mean width zero, but separate coverage requires mean
width `3 / 16`. -/
example :
    IsLeast {c : ℝ | ∃ D : Fin 2 → FinDist (Fin 3), leftFailure pC D ≤ 1 / 4 ∧
      rightFailure qC D ≤ 1 / 4 ∧ wideCost pC qC (wideFraction D) = c} (3 / 16) ∧
    IsLeast {c : ℝ | ∃ D : Fin 2 → FinDist (Fin 3), meanFailure pC qC D ≤ 1 / 4 ∧
      wideCost pC qC (wideFraction D) = c} 0 := by
  have h := separate_width_example (α := 1 / 4) (by norm_num)
  norm_num at h ⊢
  exact h
