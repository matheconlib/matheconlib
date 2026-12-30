/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.ValueDistribution
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith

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

example (D : ValueDistribution) (K : ℝ → ℝ) (ha : AntitoneOn K (Icc 0 1))
    {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1)
    (he : D.probBelow (K g) = g) : |f - g| ≤ |D.probBelow (K f) - f| :=
  D.abs_sub_le_residual ha hf hg he

/-- A point mass at zero enters exactly when the proposed rate is below half.
The benefit is continuous and decreasing, yet no rate reproduces itself. -/
example :
    let D : ValueDistribution := ⟨Measure.dirac 0, inferInstance⟩
    ¬ ∃ f ∈ Icc (0 : ℝ) 1, D.probBelow (1 / 2 - f) = f := by
  intro D
  rintro ⟨f, _, hf⟩
  rw [D.probBelow_eq_measure_Iio] at hf
  change (Measure.dirac (0 : ℝ)).real (Iio (1 / 2 - f)) = f at hf
  rw [Measure.real, Measure.dirac_apply] at hf
  by_cases h : (0 : ℝ) ∈ Iio (1 / 2 - f)
  · rw [Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one] at hf
    rw [mem_Iio] at h
    linarith
  · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero] at hf
    rw [mem_Iio] at h
    linarith

/-- Two clients use the same first-moment calculation for different income laws. -/
example {a b : ℝ} (h : a < b) :
    Integrable (fun y ↦ y) (ValueDistribution.uniformInterval a b h : Measure ℝ) ∧
    (∫ y, y ∂(ValueDistribution.uniformInterval a b h : Measure ℝ)) = (a + b) / 2 :=
  ⟨ValueDistribution.uniformInterval_integrable_id h,
    ValueDistribution.uniformInterval_integral_id h⟩
