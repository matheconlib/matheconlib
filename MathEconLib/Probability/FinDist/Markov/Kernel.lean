/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Kernel
public import MathEconLib.Probability.FinDist.Markov

/-!
# Finite Markov iteration and kernel powers

At every finite horizon, the measure of the iterated finite law is the result of applying
the corresponding power of the converted Markov kernel to the initial measure.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace MathEconLib.Probability.FinDist.Markov

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On a finite state space with measurable singletons, advancing a law by `n` steps agrees
with applying the `n`th power of the converted kernel to the law's measure. -/
theorem toMeasure_iterStep (P : α → FinDist α) (n : ℕ) (μ : FinDist α) :
    (iterStep P n μ).toMeasure = (FinDist.toKernel P ^ n) ∘ₘ μ.toMeasure := by
  induction n with
  | zero =>
    rw [iterStep_zero, pow_zero]
    exact Measure.id_comp.symm
  | succ n ih =>
    rw [iterStep_succ, step_eq_finMixture, FinDist.toMeasure_finMixture, ih, Measure.comp_assoc,
      pow_succ']
    rfl

/-- The row at `s` of the `n`th power of the converted kernel is the measure of the finite law
after `n` steps starting from the point mass at `s`. -/
theorem toKernel_pow_apply [DecidableEq α] (P : α → FinDist α) (n : ℕ) (s : α) :
    (FinDist.toKernel P ^ n) s = (iterStep P n (FinDist.pure s)).toMeasure := by
  rw [toMeasure_iterStep, FinDist.toMeasure, FinDist.toPMF_pure, PMF.toMeasure_pure]
  exact (Measure.dirac_bind (FinDist.toKernel P ^ n).measurable s).symm

end MathEconLib.Probability.FinDist.Markov
