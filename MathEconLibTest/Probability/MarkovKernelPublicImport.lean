/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib

/-! # Public compatibility of finite Markov iteration with kernel powers -/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory MathEconLib.Probability
open scoped ProbabilityTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

example (P : α → FinDist α) (n : ℕ) (μ : FinDist α) :
    (FinDist.Markov.iterStep P n μ).toMeasure = (FinDist.toKernel P ^ n) ∘ₘ μ.toMeasure :=
  FinDist.Markov.toMeasure_iterStep P n μ

example [DecidableEq α] (P : α → FinDist α) (n : ℕ) (s : α) :
    (FinDist.toKernel P ^ n) s = (FinDist.Markov.iterStep P n (FinDist.pure s)).toMeasure :=
  FinDist.Markov.toKernel_pow_apply P n s

example (P : α → FinDist α) (μ : FinDist α) :
    (FinDist.Markov.iterStep P 0 μ).toMeasure = μ.toMeasure := by
  have h := FinDist.Markov.toMeasure_iterStep P 0 μ
  rw [pow_zero] at h
  exact h.trans Measure.id_comp

example (P : α → FinDist α) (μ : FinDist α) :
    (FinDist.Markov.iterStep P 1 μ).toMeasure = FinDist.toKernel P ∘ₘ μ.toMeasure := by
  simpa only [pow_one] using FinDist.Markov.toMeasure_iterStep P 1 μ
