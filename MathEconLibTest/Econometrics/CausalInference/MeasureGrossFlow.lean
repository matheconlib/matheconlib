/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Econometrics.CausalInference.MeasureGrossFlow

/-! # Switching bound and exit recovery for probability measures -/

open MeasureTheory MathEconLib.CausalInference.GrossFlow

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [MeasurableSingletonClass C] [Fintype C] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X Y : Ω → C) (hx : Measurable X) (hy : Measurable Y)

include hx hy in
example : tvDist (μ.map X) (μ.map Y) / 2 ≤ μ.real {ω | X ω ≠ Y ω} := by
  rw [← sub_nonneg, cancellation μ X Y hx hy]
  exact Finset.sum_nonneg fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg

include hx hy in
example (h : μ.real {ω | X ω ≠ Y ω} = tvDist (μ.map X) (μ.map Y) / 2) (c : C) :
    outflow μ X Y c = max 0 ((μ.map X).real {c} - (μ.map Y).real {c}) := by
  apply entry_of_tight μ Y X hy hx
  rw [tvDist_comm, show {ω | Y ω ≠ X ω} = {ω | X ω ≠ Y ω} by ext; simp [ne_comm]]
  exact h
