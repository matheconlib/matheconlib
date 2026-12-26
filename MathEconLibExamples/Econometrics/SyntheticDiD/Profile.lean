/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit
import Mathlib.Tactic.Ring

/-! # Exact invariance under donor and target offsets
An unpenalized intercept absorbs arbitrary constant offsets in each donor row
and in the target. No averaging, rank, or ridge sign assumption is needed.
-/

@[expose] public section
open BigOperators MathEconLib.Probability
namespace MathEconLib.Examples.Econometrics.SyntheticDiD
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Row and target offsets are exactly absorbed by the intercept. -/
theorem loss_shift (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (rowOffset : I → ℝ) (targetOffset : ℝ) (w : FinDist I) (a : ℝ) :
    loss (fun i j ↦ x i j + rowOffset i) (fun j ↦ y j + targetOffset) ridge w a =
      loss x y ridge w (a + w.expect rowOffset - targetOffset) := by
  unfold loss
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he : w.expect (fun i ↦ x i j + rowOffset i) =
      w.expect (fun i ↦ x i j) + w.expect rowOffset := w.expect_add _ _
  rw [he]
  ring

/-- Optimality transfers under arbitrary donor and target offsets. -/
theorem isFit_shift_iff (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (rowOffset : I → ℝ) (targetOffset : ℝ) (w : FinDist I) (a : ℝ) :
    IsFit (fun i j ↦ x i j + rowOffset i) (fun j ↦ y j + targetOffset) ridge w a ↔
      IsFit x y ridge w (a + w.expect rowOffset - targetOffset) := by
  constructor
  · intro h v b
    have hh := h v (b - v.expect rowOffset + targetOffset)
    rw [loss_shift, loss_shift] at hh
    convert hh using 1
    congr 1
    ring
  · intro h v b
    rw [loss_shift, loss_shift]
    exact h v (b + v.expect rowOffset - targetOffset)

/-- Subtracting row and target offsets gives the usual centered-data loss identity. -/
theorem loss_center (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (rowOffset : I → ℝ) (targetOffset : ℝ) (w : FinDist I) (a : ℝ) :
    loss (fun i j ↦ x i j - rowOffset i) (fun j ↦ y j - targetOffset) ridge w a =
      loss x y ridge w (a - w.expect rowOffset + targetOffset) := by
  unfold loss
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he : w.expect (fun i ↦ x i j - rowOffset i) =
      w.expect (fun i ↦ x i j) - w.expect rowOffset := w.expect_sub _ _
  rw [he]
  ring

/-- A centered-data optimizer is an optimizer for the original data after
adjusting its intercept. The offsets need not actually be sample means. -/
theorem isFit_center_iff (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (rowOffset : I → ℝ) (targetOffset : ℝ) (w : FinDist I) (a : ℝ) :
    IsFit (fun i j ↦ x i j - rowOffset i) (fun j ↦ y j - targetOffset) ridge w a ↔
      IsFit x y ridge w (a - w.expect rowOffset + targetOffset) := by
  constructor
  · intro h v b
    have hh := h v (b + v.expect rowOffset - targetOffset)
    rw [loss_center, loss_center] at hh
    convert hh using 1
    congr 1
    ring
  · intro h v b
    rw [loss_center, loss_center]
    exact h v (b - v.expect rowOffset + targetOffset)

end MathEconLib.Examples.Econometrics.SyntheticDiD
