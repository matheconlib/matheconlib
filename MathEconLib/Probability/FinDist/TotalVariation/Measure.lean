/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import MathEconLib.Probability.FinDist.TotalVariation.Event

/-!
# Total variation for induced finite probability measures

The finite event bound is also a comparison between the induced probability measures.
-/

public section

open MeasureTheory

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- On a measurable event, the real-valued measure of `p` is bounded by that of `q` plus their
finite total variation distance. -/
theorem toMeasure_real_le_add_tv (p q : FinDist α) {A : Set α} (hA : MeasurableSet A) :
    p.toMeasure.real A ≤ q.toMeasure.real A + p.tv q := by
  classical
  rw [p.toMeasure_real_apply hA, q.toMeasure_real_apply hA]
  have h : p.probEvent A - q.probEvent A ≤ p.tv q :=
    (le_abs_self _).trans (p.abs_probEvent_sub_le_tv q A)
  simpa only [add_comm] using sub_le_iff_le_add.mp h

end MathEconLib.Probability.FinDist
