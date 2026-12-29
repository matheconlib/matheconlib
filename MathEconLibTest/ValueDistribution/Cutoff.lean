/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.ValueDistribution
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Cost cutoffs through the public value-distribution API -/

open MathEconLib MeasureTheory Set

example (D : ValueDistribution) (t : ℝ) :
    D.probBelow t = (D : Measure ℝ).real (Iio t) :=
  D.probBelow_eq_measure_Iio t

/-- A population exactly indifferent at the posted price all buy, while none
enters under the strict cost rule. -/
example (t : ℝ) :
    let D : ValueDistribution := ⟨Measure.dirac t, inferInstance⟩
    D.probBelow t = 0 ∧ D.probAtLeast t = 1 := by
  intro D
  rw [D.probBelow_eq_measure_Iio, D.probAtLeast_eq_one_sub_measure_Iio]
  have hz : (D : Measure ℝ).real (Iio t) = 0 := by
    change (Measure.dirac t).real (Iio t) = 0
    simp [Measure.real]
  simp [hz]

example (D E : ValueDistribution) :
    StochasticLE (D : Measure ℝ) (E : Measure ℝ) ↔ ∀ t, E.probBelow t ≤ D.probBelow t :=
  ValueDistribution.stochasticLE_iff_forall_probBelow_le

example (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)]
    (B : ℝ → ℝ) (hc : ContinuousOn B (Icc 0 1)) (ha : AntitoneOn B (Icc 0 1)) :
    ∃! f, f ∈ Icc (0 : ℝ) 1 ∧ D.probBelow (B f) = f :=
  D.existsUnique_probBelow_fixedPoint hc ha
