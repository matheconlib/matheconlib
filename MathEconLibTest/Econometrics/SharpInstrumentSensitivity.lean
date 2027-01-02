/-
Copyright (c) 2026 Tetsuya Kaji, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.SharpInstrumentSensitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The sharp interval at particular error bounds -/

set_option linter.privateModule false

open MathEconLib.Identification
open MathEconLib.Examples.Econometrics
open MathEconLib.Examples.Econometrics.SharpInstrumentSensitivity

/-- The contrast and its data, as in the example. -/
private noncomputable abbrev contrasts (ε : ℝ) : Set ℝ :=
  identifiedSet (models ε) (fun m => firstStage.mulVecLin m.1 + m.2)
    (fun m => DualRepresentation.total ![-1, 0, 1] m.1) means

/-- At the smallest error bound that fits the data, the contrast lies between the two values that
exact moment restrictions would give with one of the redundant instrument values removed. -/
example : contrasts (1 / 2) = Set.Icc 4 6 := by
  rw [contrasts, contrast_identifiedSet le_rfl]
  norm_num

/-- At an error bound of `3 / 8` the intervals from the two weights still overlap, but no structural
function fits. A few valid intervals need not reveal this. -/
example : Set.Icc (6 - 4 * (3 / 8 : ℝ)) (4 + 4 * (3 / 8)) ≠ ∅ ∧
    ¬ ∃ h : Fin 3 → ℝ, ∀ z, |means z - (firstStage.mulVec h) z| ≤ 3 / 8 := by
  rw [exists_fit_iff, ← Set.nonempty_iff_ne_empty, Set.nonempty_Icc]
  norm_num

/-- Every compatible contrast is positive when the error bound is below `3 / 2`. -/
example {ε t : ℝ} (hε₀ : 1 / 2 ≤ ε) (hε : ε < 3 / 2) (ht : t ∈ contrasts ε) : 0 < t := by
  rw [contrasts, contrast_identifiedSet hε₀] at ht
  linarith [ht.1]

/-- A zero contrast fits the data at the error bound `3 / 2`. -/
example : (0 : ℝ) ∈ contrasts (3 / 2) := by
  rw [contrasts, contrast_identifiedSet (by norm_num)]
  norm_num

private noncomputable abbrev oneSidedContrasts (δ : ℝ) : Set ℝ :=
  identifiedSet (Set.univ ×ˢ Set.Icc 0 ![0, δ, δ])
    (fun m ↦ firstStage.mulVecLin m.1 + m.2)
    (fun m ↦ DualRepresentation.total ![-1, 0, 1] m.1) means

-- With one-sided errors the data fail to fit at the symmetric threshold.
example : ¬ ∃ h : Fin 3 → ℝ, means - firstStage.mulVecLin h ∈
    Set.Icc 0 ![0, 1/2, 1/2] := by
  rw [exists_oneSided_fit_iff (by norm_num)]
  norm_num

example : oneSidedContrasts (1/2) = ∅ := by
  rw [oneSidedContrasts, oneSided_contrast_identifiedSet (by norm_num)]
  exact Set.Icc_eq_empty_of_lt (by norm_num)

-- At the first compatible allowance, the contrast is point identified.
example : oneSidedContrasts 1 = {4} := by
  rw [oneSidedContrasts, oneSided_contrast_identifiedSet (by norm_num)]
  norm_num

example : oneSidedContrasts 2 = Set.Icc 2 4 := by
  rw [oneSidedContrasts, oneSided_contrast_identifiedSet (by norm_num)]
  norm_num
