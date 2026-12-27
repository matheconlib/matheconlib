/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.DualRepresentation
import Mathlib.Tactic.NormNum

/-!
# Tests for dual representations of linear targets
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Examples.Econometrics.DualRepresentation Matrix

example {X : Type*} [Fintype X] (w b : X → ℝ) : total w b = ∑ x, w x * b x :=
  total_apply w b

example {X : Type*} [Fintype X] {w s ρ : X → ℝ} (h : ∀ x, ρ x * s x = w x) :
    total ρ ∘ₗ cellMoments s = total w :=
  total_comp_cellMoments h

example {X : Type*} [Fintype X] (w s p : X → ℝ) (hp : ∃ b, cellMoments s b = p) :
    IsPointIdentified Set.univ (cellMoments s) (total w) p ↔ ∀ x, s x = 0 → w x = 0 :=
  total_identified_iff w s p hp

example {X : Type*} [Fintype X] (c e e' b m : X → ℝ) (he : ∀ x, c x ≠ 0 → e x ≠ 0)
    (he' : ∀ x, c x ≠ 0 → e' x ≠ 0) :
    ∑ x, c x * (m x + e x * (b x - m x) / e' x) - ∑ x, c x * b x =
      ∑ x, c x * ((e' x - e x) * (m x - b x) / e' x) :=
  aipw_error c e e' b m he he'

/-- The second cell has zero target weight, and both its true and candidate propensities are zero.
Overlap is needed only on the first cell, where both candidates are wrong and the error is one. -/
example :
    let c : Fin 2 → ℝ := ![1, 0]
    let e : Fin 2 → ℝ := ![1 / 2, 0]
    let e' : Fin 2 → ℝ := ![1 / 4, 0]
    let b : Fin 2 → ℝ := ![2, 5]
    let m : Fin 2 → ℝ := ![1, 7]
    ∑ x, c x * (m x + e x * (b x - m x) / e' x) - ∑ x, c x * b x = 1 := by
  intro c e e' b m
  rw [aipw_error c e e' b m (by simp [c, e, Fin.forall_fin_two])
    (by simp [c, e', Fin.forall_fin_two])]
  norm_num [c, e, e', b, m, Fin.sum_univ_two]

example {X Z : Type*} [Fintype X] [Fintype Z] (P : Matrix Z X ℝ) (l : X → ℝ) (p : Z → ℝ)
    (hp : ∃ h, P.mulVecLin h = p) :
    IsPointIdentified Set.univ P.mulVecLin (total l) p ↔ ∃ q : Z → ℝ, q ᵥ* P = l :=
  instrument_identified_iff P l p hp

example (p : Fin 2 → ℝ) (hp : ∃ h, firstStage.mulVecLin h = p) :
    identifiedSet Set.univ firstStage.mulVecLin (fun h => h 2 - h 0) p = {2 * (p 1 - p 0)} :=
  contrast_value p hp

example : ¬ IsPointIdentified Set.univ firstStage.mulVecLin (fun h => h 0) 0 :=
  level_not_identified
