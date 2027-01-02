/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ties in unregularized simplex least squares

Although zero-ridge weights need not be unique, all optimal fitted predictions
agree. Fixing one observation as an anchor eliminates the intercept and expresses
the entire optimal weight set by linear equalities on the simplex.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics LinearRegression

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

open Profile

private theorem centered_residual {x : I → J → ℝ} {y : J → ℝ} {w : FinDist I} {a : ℝ}
    (hw : IsFit x y 0 w a) :
    centered y - w.expect (fun i ↦ centered (x i)) =
      series y - w.expect (fun i ↦ series (x i)) - constant J a := by
  have ha := (isLeastSquaresCoeff_iff_fitted_eq_starProjection (constant J) _ a).1
    ((normal_iff x y w a).2 ((Profile.isFit_iff x y 0 w a).1 hw).1)
  have he : residualMaker (constant J) (series y - w.expect (fun i ↦ series (x i))) =
      series y - w.expect (fun i ↦ series (x i)) - _ :=
    Submodule.starProjection_orthogonal_val (K := (constant J).range) _
  rw [ha, ← he]
  simp only [centered, map_sub, FinDist.expect_eq_sum, map_sum, map_smul]

/-- A zero-ridge candidate is optimal exactly when its fitted predictions match
those of an existing optimum. This includes empty observation types. -/
theorem IsFit.zero_iff {x : I → J → ℝ} {y : J → ℝ} {w : FinDist I} {a : ℝ}
    (hw : IsFit x y 0 w a) (v : FinDist I) (b : ℝ) :
    IsFit x y 0 v b ↔ ∀ j, b + v.expect (fun i ↦ x i j) =
      a + w.expect (fun i ↦ x i j) := by
  constructor
  · intro hv
    have he := SimplexLeastSquares.expect_eq_of_forall_loss_le (fun _ ↦ le_rfl)
      ((Profile.isFit_iff x y 0 w a).1 hw).2 ((Profile.isFit_iff x y 0 v b).1 hv).2
    have h := centered_residual hv
    rw [he, centered_residual hw] at h
    intro j
    have hj := congrArg (fun z : EuclideanSpace ℝ J ↦ z j) h
    simp only [PiLp.sub_apply, expect_series] at hj
    change y j - w.expect (fun i ↦ x i j) - a = y j - v.expect (fun i ↦ x i j) - b at hj
    linarith
  · intro h u c
    have heq : loss x y 0 v b = loss x y 0 w a := by
      simp only [loss, h, zero_mul, add_zero]
    rw [heq]
    exact hw u c

/-- Eliminating the free intercept characterizes optimal weights by linear
constraints on predictor differences from an arbitrary anchor observation. -/
theorem IsFit.exists_zero_iff {x : I → J → ℝ} {y : J → ℝ}
    {w : FinDist I} {a : ℝ} (hw : IsFit x y 0 w a) (v : FinDist I) (j₀ : J) :
    (∃ b, IsFit x y 0 v b) ↔
      ∀ j, v.expect (fun i ↦ x i j - x i j₀) =
        w.expect (fun i ↦ x i j - x i j₀) := by
  constructor
  · rintro ⟨b, hb⟩ j
    have h := (hw.zero_iff v b).mp hb
    rw [FinDist.expect_sub, FinDist.expect_sub]
    linarith [h j, h j₀]
  · intro h
    refine ⟨a + w.expect (fun i ↦ x i j₀) - v.expect (fun i ↦ x i j₀), ?_⟩
    apply (hw.zero_iff v _).mpr
    intro j
    have hj := h j
    rw [FinDist.expect_sub, FinDist.expect_sub] at hj
    linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD
