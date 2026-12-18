/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public API checks for martingale event increments
-/

open MeasureTheory Set
open scoped ENNReal

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P : Measure Ω} {g : Lp ℝ ∞ P}

example : g ∈ 𝓕.elementaryIncrements X P ↔ ∃ f ∈ 𝓕.eventIncrements X, g =ᵐ[P] f :=
  Filtration.mem_elementaryIncrements_iff

-- Existing clients can still unpack the asset, interval and event directly.
example : g ∈ 𝓕.elementaryIncrements X P ↔
    ∃ (j : J) (s t : ι), s ≤ t ∧ ∃ A : Set Ω, MeasurableSet[𝓕 s] A ∧
      g =ᵐ[P] A.indicator (fun ω ↦ X j t ω - X j s ω) :=
  Iff.rfl
