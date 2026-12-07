/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Finite monotone transition API and economic regressions

All results are exercised through the public umbrella. A two-state persistence/reset
process illustrates the comparison at arbitrary finite horizons.
-/

open MeasureTheory MathEconLib MathEconLib.Probability

-- Regression-only module; no declarations are intentionally exported.
set_option linter.privateModule false

namespace MathEconLibTest.FinDistMonotoneTransition

example {ι α : Type*} [Preorder ι] [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] (P : ι → FinDist α) :
    (∀ u : α → ℝ, Monotone u → Monotone (fun i ↦ (P i).expect u)) ↔
      ∀ i j : ι, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure :=
  FinDist.monotone_expect_iff_stochasticLE_rows P

example {ι α : Type*} [Fintype ι] [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] (d : FinDist ι) (P Q : ι → FinDist α)
    (h : ∀ i, StochasticLE (P i).toMeasure (Q i).toMeasure) :
    StochasticLE (FinDist.finMixture d P).toMeasure (FinDist.finMixture d Q).toMeasure :=
  FinDist.stochasticLE_toMeasure_finMixture d h

/-- With probability one half the household remains at its current wealth state, and
with probability one half it resets to state zero. -/
private noncomputable def reset (i : Fin 2) : FinDist (Fin 2) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure i)

private theorem reset_ordered (i j : Fin 2) (hij : i ≤ j) :
    StochasticLE (reset i).toMeasure (reset j).toMeasure := by
  unfold reset
  exact FinDist.stochasticLE_toMeasure_mixture _
    (StochasticLE.refl _) (FinDist.stochasticLE_toMeasure_pure_iff.2 hij)

/-- A household initially at state zero remains stochastically below one initially at
state one at every finite horizon under the common stochastic transition. -/
example (n : ℕ) :
    StochasticLE
      (((fun d : FinDist (Fin 2) ↦ FinDist.finMixture d reset)^[n])
        (FinDist.pure 0)).toMeasure
      (((fun d : FinDist (Fin 2) ↦ FinDist.finMixture d reset)^[n])
        (FinDist.pure 1)).toMeasure :=
  FinDist.stochasticLE_toMeasure_iterate_finMixture
    (FinDist.stochasticLE_toMeasure_pure_iff.2 (show (0 : Fin 2) ≤ 1 by decide))
    reset reset_ordered n

/-- An increasing continuation payoff remains increasing under the reset process. -/
example (u : Fin 2 → ℝ) (hu : Monotone u) :
    Monotone (fun i ↦ (reset i).expect u) :=
  (FinDist.monotone_expect_iff_stochasticLE_rows reset).2 reset_ordered u hu

end MathEconLibTest.FinDistMonotoneTransition
