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

example (P : α → FinDist α) (μ : FinDist α) :
    (FinDist.Markov.iterStep P 0 μ).toMeasure = μ.toMeasure := by
  have h := FinDist.Markov.toMeasure_iterStep P 0 μ
  rw [pow_zero] at h
  exact h.trans Measure.id_comp

example (P : α → FinDist α) (μ : FinDist α) :
    (FinDist.Markov.iterStep P 1 μ).toMeasure = FinDist.toKernel P ∘ₘ μ.toMeasure := by
  simpa only [pow_one] using FinDist.Markov.toMeasure_iterStep P 1 μ

/-- A stationary finite law induces a measure invariant under every kernel power. -/
example (P : α → FinDist α) (μ : FinDist α) :
    FinDist.finMixture μ P = μ ↔ ∀ n : ℕ, (FinDist.toKernel P ^ n).Invariant μ.toMeasure := by
  constructor
  · intro h n
    change (FinDist.toKernel P ^ n) ∘ₘ μ.toMeasure = μ.toMeasure
    rw [← FinDist.Markov.toMeasure_iterStep, (FinDist.Markov.stationary_iff_iterStep P μ).mp h n]
  · intro h
    exact (FinDist.stationary_iff_invariant μ P).mpr (by simpa only [pow_one] using h 1)

/-- A point mass returns after two flips, although one flip changes its state. -/
example [MeasurableSpace Bool] [MeasurableSingletonClass Bool] :
    ∃ P : Bool → FinDist Bool,
      (FinDist.toKernel P ^ 2).Invariant (FinDist.pure false).toMeasure ∧
        ¬ (FinDist.toKernel P).Invariant (FinDist.pure false).toMeasure := by
  let P : Bool → FinDist Bool := fun b ↦ FinDist.pure (!b)
  have flipStep (b : Bool) :
      FinDist.Markov.step P (FinDist.pure b) = FinDist.pure (!b) :=
    FinDist.finMixture_pure_left b P
  have htwo : FinDist.Markov.iterStep P (1 + 1) (FinDist.pure false) = FinDist.pure false := by
    rw [FinDist.Markov.iterStep_succ, FinDist.Markov.iterStep_succ, FinDist.Markov.iterStep_zero,
      flipStep, flipStep, Bool.not_not]
  refine ⟨P, ?_, ?_⟩
  · rw [Kernel.Invariant, ← FinDist.Markov.toMeasure_iterStep]
    exact congrArg FinDist.toMeasure htwo
  · intro h
    have hstationary := (FinDist.stationary_iff_invariant (FinDist.pure false) P).mpr h
    have hmass : (FinDist.pure true).pmf false = (FinDist.pure false).pmf false :=
      congrArg (fun μ : FinDist Bool ↦ μ.pmf false) ((flipStep false).symm.trans hstationary)
    rw [FinDist.pure_pmf_of_ne (show true ≠ false by decide), FinDist.pure_pmf_self] at hmass
    exact zero_ne_one hmass
