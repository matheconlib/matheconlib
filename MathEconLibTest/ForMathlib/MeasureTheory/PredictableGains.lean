/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public API check for bounded predictable gains
-/

open MeasureTheory
open scoped InnerProductSpace

example {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {𝓕 : Filtration ℕ m} {P : Measure Ω} [IsFiniteMeasure P]
    {S : ℕ → Ω → F} (hM : Martingale S 𝓕 P) {s t : ℕ} (hst : s ≤ t) {h : Ω → F}
    (hh : StronglyMeasurable[𝓕 s] h) {C : ℝ} (hb : ∀ ω, ‖h ω‖ ≤ C) :
    Integrable (fun ω ↦ ⟪h ω, S t ω - S s ω⟫_ℝ) P ∧
    P[fun ω ↦ ⟪h ω, S t ω - S s ω⟫_ℝ | 𝓕 s] =ᵐ[P] 0 :=
  hM.integrable_condExp_inner_sub_eq_zero hst hh hb
