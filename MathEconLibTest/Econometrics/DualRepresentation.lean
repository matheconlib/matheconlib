/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.DualRepresentation

/-!
# Tests for dual representations of linear targets
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Examples.Econometrics.DualRepresentation Matrix

example {X : Type*} [Fintype X] {w s ρ : X → ℝ} (h : ∀ x, ρ x * s x = w x) :
    total ρ ∘ₗ cellMoments s = total w :=
  total_comp_cellMoments h

example {X : Type*} [Fintype X] (w s p : X → ℝ) (hp : ∃ b, cellMoments s b = p) :
    IsPointIdentified Set.univ (cellMoments s) (total w) p ↔ ∀ x, s x = 0 → w x = 0 :=
  total_identified_iff w s p hp

example {X : Type*} [Fintype X] (c e e' b m : X → ℝ) (he : ∀ x, e x ≠ 0) (he' : ∀ x, e' x ≠ 0) :
    ∑ x, c x * (m x + e x * (b x - m x) / e' x) - ∑ x, c x * b x =
      ∑ x, c x * ((e' x - e x) * (m x - b x) / e' x) :=
  aipw_error c e e' b m he he'

example {X Z : Type*} [Fintype X] [Fintype Z] (P : Matrix Z X ℝ) (l : X → ℝ) (p : Z → ℝ)
    (hp : ∃ h, P.mulVecLin h = p) :
    IsPointIdentified Set.univ P.mulVecLin (total l) p ↔ ∃ q : Z → ℝ, q ᵥ* P = l :=
  instrument_identified_iff P l p hp

example (p : Fin 2 → ℝ) (hp : ∃ h, firstStage.mulVecLin h = p) :
    identifiedSet Set.univ firstStage.mulVecLin (fun h => h 2 - h 0) p = {2 * (p 1 - p 0)} :=
  contrast_value p hp

example : ¬ IsPointIdentified Set.univ firstStage.mulVecLin (fun h => h 0) 0 :=
  level_not_identified
