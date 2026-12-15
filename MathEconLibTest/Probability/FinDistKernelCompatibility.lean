/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import MathEconLibExamples.Probability.EmploymentFlows

/-!
# Public finite transition/kernel compatibility

Pin the heterogeneous source and target signatures and the composition law.
The destination measurable space is arbitrary in the measure-application theorem.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory MathEconLib.Probability
open scoped ProbabilityTheory

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]

example (P : A → FinDist B) (a : A) : FinDist.toKernel P a = (P a).toMeasure :=
  FinDist.toKernel_apply P a

example (P : A → FinDist B) : IsMarkovKernel (FinDist.toKernel P) :=
  inferInstance

example (μ : FinDist A) (P : A → FinDist B) :
    (FinDist.finMixture μ P).toMeasure = FinDist.toKernel P ∘ₘ μ.toMeasure :=
  FinDist.toMeasure_finMixture μ P

example [MeasurableSingletonClass B] [MeasurableSpace C]
    (P : A → FinDist B) (Q : B → FinDist C) :
    FinDist.toKernel (fun a ↦ FinDist.finMixture (P a) Q) =
      FinDist.toKernel Q ∘ₖ FinDist.toKernel P :=
  FinDist.toKernel_finMixture P Q

/-- Finite two-step propagation agrees with applying the composed kernel to the initial law. -/
example [MeasurableSingletonClass B] [MeasurableSpace C]
    (μ : FinDist A) (P : A → FinDist B) (Q : B → FinDist C) :
    (FinDist.finMixture (FinDist.finMixture μ P) Q).toMeasure =
      (FinDist.toKernel Q ∘ₖ FinDist.toKernel P) ∘ₘ μ.toMeasure := by
  rw [FinDist.toMeasure_finMixture, FinDist.toMeasure_finMixture, Measure.comp_assoc]

example (μ : FinDist A) (P : A → FinDist A) :
    FinDist.finMixture μ P = μ ↔ (FinDist.toKernel P).Invariant μ.toMeasure :=
  FinDist.stationary_iff_invariant μ P

/-- A point mass is invariant precisely when its own transition row leaves it unchanged.
No condition on any other row is necessary. -/
private theorem pure_invariant_iff [DecidableEq A] (P : A → FinDist A) (a : A) :
    (FinDist.toKernel P).Invariant (FinDist.pure a).toMeasure ↔ P a = FinDist.pure a := by
  rw [← FinDist.stationary_iff_invariant, FinDist.finMixture_pure_left]

/-- Absorption is a positive witness; the other point mass is not invariant. -/
example [DecidableEq A] (a b : A) (hab : a ≠ b) :
    (FinDist.toKernel (fun _ : A ↦ FinDist.pure b)).Invariant (FinDist.pure b).toMeasure ∧
      ¬ (FinDist.toKernel (fun _ : A ↦ FinDist.pure b)).Invariant (FinDist.pure a).toMeasure := by
  constructor
  · exact (pure_invariant_iff _ b).2 rfl
  · intro h
    have heq := (pure_invariant_iff _ a).1 h
    have hm := congrArg (fun d : FinDist A ↦ d.pmf b) heq
    rw [FinDist.pure_pmf_self, FinDist.pure_pmf_of_ne hab] at hm
    exact one_ne_zero hm

/-! ## Employment transition regression (#464) -/

open MathEconLib.Examples.Probability.EmploymentFlows

/-- The explicit employment law is invariant as a measure as well as a finite
distribution. The measurable structure need only have measurable singletons. -/
example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    (FinDist.toKernel row).Invariant stationaryLaw.toMeasure :=
  (FinDist.stationary_iff_invariant stationaryLaw row).mp finMixture_stationaryLaw

/-- The invariant law has an employment share of four fifths and an unemployment share of
one fifth. -/
example : stationaryLaw.pmf 0 = (4 : ℝ) / 5 ∧ stationaryLaw.pmf 1 = (1 : ℝ) / 5 :=
  ⟨stationaryLaw_pmf_zero, stationaryLaw_pmf_one⟩
