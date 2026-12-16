/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Composition of probability measure pushforwards
-/

@[expose] public section

namespace MeasureTheory.ProbabilityMeasure

/-- Pushing a probability measure forward along two measurable functions in succession agrees
with the pushforward along their composition. -/
theorem map_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : ProbabilityMeasure α} {f : α → β} {g : β → γ}
    (hg : Measurable g) (hf : Measurable f) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  toMeasure_injective (Measure.map_map hg hf)

end MeasureTheory.ProbabilityMeasure
