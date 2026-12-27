/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public API checks for predictable gains and moments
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

example {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {𝓕 : Filtration ℕ m} {P : Measure Ω} [IsFiniteMeasure P]
    {S : ℕ → Ω → F} (hM : Martingale S 𝓕 P) {t : ℕ} {W : Ω → ℝ} {h : Ω → F}
    (hW : StronglyMeasurable[𝓕 t] W) (hh : StronglyMeasurable[𝓕 t] h)
    (hi : Integrable (fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ) P) :
    P[fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ | 𝓕 t] =ᵐ[P] W :=
  hM.condExp_add_inner_sub hW hh hi

example {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℕ m}
    {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Ω → E} (hM : Martingale S 𝓕 P)
    {t : ℕ} {z : Ω → ℝ} (hz : StronglyMeasurable[𝓕 t] z)
    (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0 :=
  hM.setIntegral_smul_sub_eq_zero hz hb hA
