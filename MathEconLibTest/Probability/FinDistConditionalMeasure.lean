/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

import MathEconLib

/-!
# Finite conditioning and Mathlib's conditional measure: API pin

This client imports only the public `MathEconLib` umbrella. It pins
`FinDist.toMeasure_conditionalOn` on positive-mass measurable events, and checks one client use:
reading Mathlib's conditional measure of an event as the finite ratio
`probEvent (A ∩ B) / probEvent A`.
-/

open MeasureTheory MathEconLib.Probability

universe u

namespace MathEconLibTest.FinDistConditionalMeasure

/-! ## API pin -/

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] (d : FinDist α) {A : Set α}
    [DecidablePred (· ∈ A)], MeasurableSet A → ∀ hpos : 0 < d.probEvent A,
    (d.conditionalOn A hpos).toMeasure = ProbabilityTheory.cond d.toMeasure A :=
  @FinDist.toMeasure_conditionalOn

/-! ## Client use -/

/-- Mathlib's conditional measure of a measurable event is the finite ratio of event
probabilities, obtained by rewriting with `toMeasure_conditionalOn` and computing on the finite
side. -/
example {α : Type u} [Fintype α] [MeasurableSpace α] (d : FinDist α) {A B : Set α}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A ∩ B)]
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hpos : 0 < d.probEvent A) :
    ProbabilityTheory.cond d.toMeasure A B =
      ENNReal.ofReal (d.probEvent (A ∩ B) / d.probEvent A) := by
  rw [← FinDist.toMeasure_conditionalOn d hA hpos, FinDist.toMeasure_apply _ hB,
    FinDist.probEvent_conditionalOn d A B hpos]

end MathEconLibTest.FinDistConditionalMeasure
