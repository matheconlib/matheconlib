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

-- Pin the heterogeneous source/destination theorem separately from the same-state iteration.
example {ι α : Type*} [Fintype ι] [MeasurableSpace ι] [Preorder ι]
    [MeasurableSingletonClass ι] [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] {p q : FinDist ι}
    (h : StochasticLE p.toMeasure q.toMeasure) (P : ι → FinDist α)
    (hP : ∀ i j : ι, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure) :
    StochasticLE (FinDist.finMixture p P).toMeasure (FinDist.finMixture q P).toMeasure :=
  FinDist.stochasticLE_toMeasure_finMixture_of_monotone h P hP

example {α : Type*} [Fintype α] [MeasurableSpace α] [Preorder α]
    [MeasurableSingletonClass α] {p q : FinDist α} (h : StochasticLE p.toMeasure q.toMeasure)
    (P : α → FinDist α) (hP : ∀ i j : α, i ≤ j → StochasticLE (P i).toMeasure (P j).toMeasure)
    (n : ℕ) :
    StochasticLE (((fun d : FinDist α ↦ FinDist.finMixture d P)^[n]) p).toMeasure
      (((fun d : FinDist α ↦ FinDist.finMixture d P)^[n]) q).toMeasure :=
  FinDist.stochasticLE_toMeasure_iterate_finMixture h P hP n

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

/-- Signed continuation payoffs are permitted: the reset process gives expected
payoffs -1 and -1/2 at the two wealth states. -/
private def shiftedUtility (i : Fin 2) : ℝ := ((i : ℕ) : ℝ) - 1

example : (reset 0).expect shiftedUtility = -1 ∧
    (reset 1).expect shiftedUtility = -(1 / 2) := by
  constructor <;> norm_num [reset, FinDist.expect_mixture, FinDist.expect_pure, shiftedUtility]

private noncomputable def flip (i : Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if i = 0 then 1 else 0)

/-- The monotonicity hypothesis matters: a deterministic flip reverses the initial
stochastic order in one step. -/
example : StochasticLE (FinDist.pure (0 : Fin 2)).toMeasure (FinDist.pure 1).toMeasure ∧
    ¬ StochasticLE (FinDist.finMixture (FinDist.pure (0 : Fin 2)) flip).toMeasure
      (FinDist.finMixture (FinDist.pure 1) flip).toMeasure := by
  refine ⟨FinDist.stochasticLE_toMeasure_pure_iff.2 (by decide), ?_⟩
  rw [FinDist.finMixture_pure_left, FinDist.finMixture_pure_left]
  simp only [flip, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  intro h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (FinDist.stochasticLE_toMeasure_pure_iff.1 h)

/-- Combine the wealth reset with a deterministic map into three earnings brackets. -/
example {p q : FinDist (Fin 2)} (h : StochasticLE p.toMeasure q.toMeasure) :
    StochasticLE
      (FinDist.finMixture (FinDist.finMixture p reset)
        (fun i ↦ FinDist.pure (Fin.castLE (by decide : 2 ≤ 3) i))).toMeasure
      (FinDist.finMixture (FinDist.finMixture q reset)
        (fun i ↦ FinDist.pure (Fin.castLE (by decide : 2 ≤ 3) i))).toMeasure := by
  rw [FinDist.finMixture_assoc, FinDist.finMixture_assoc]
  apply FinDist.stochasticLE_toMeasure_finMixture_of_monotone h
  apply FinDist.stochasticLE_toMeasure_finMixture_comp_of_monotone _ _ reset_ordered
  intro i j hij
  exact FinDist.stochasticLE_toMeasure_pure_iff.2 (show i.val ≤ j.val from hij)

end MathEconLibTest.FinDistMonotoneTransition
