/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.BoundedExclusionIdentification

/-! # Bounded-exclusion compatibility through the shared identification API -/

-- This module contains only compile-time tests.
set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Examples.Econometrics

variable {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω) (δ : ℝ)

example : D.identifiedSlopes δ =
    identifiedSet {m : ℝ × ℝ × (Ω → ℝ) | D.MeanExclusionWithin δ m.2.2}
      (fun m ω => m.1 + m.2.1 * D.regressor ω + m.2.2 ω) (fun m => m.2.1) D.outcome :=
  D.identifiedSlopes_eq_identifiedSet δ

example (β : ℝ) :
    β ∈ identifiedSet {m : ℝ × ℝ × (Ω → ℝ) | D.MeanExclusionWithin δ m.2.2}
      (fun m ω => m.1 + m.2.1 * D.regressor ω + m.2.2 ω) (fun m => m.2.1) D.outcome ↔
        |D.reducedForm - β * D.firstStage| ≤ δ := by
  rw [← D.identifiedSlopes_eq_identifiedSet, D.mem_identifiedSlopes_iff]

example (S : Set ℝ) : D.identifiedSlopesWith S =
    identifiedSet {m : ℝ × ℝ × (Ω → ℝ) | D.contrast m.2.2 ∈ S}
      (fun m ω ↦ m.1 + m.2.1 * D.regressor ω + m.2.2 ω) (fun m ↦ m.2.1) D.outcome :=
  D.identifiedSlopesWith_eq_identifiedSet S

open BoundedExclusionExamples in
example :
    identifiedSet {m : ℝ × ℝ × (Fin 4 → ℝ) | sample.contrast m.2.2 ∈ ({-1, 1} : Set ℝ)}
      (fun m ω ↦ m.1 + m.2.1 * sample.regressor ω + m.2.2 ω) (fun m ↦ m.2.1) sample.outcome =
        {-3, -1} := by
  rw [← sample.identifiedSlopesWith_eq_identifiedSet, sample_identifiedSlopesWith_twoPoint]
