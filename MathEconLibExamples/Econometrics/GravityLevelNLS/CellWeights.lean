/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.GravityLevelNLS
import Mathlib.Tactic.Ring

/-!
# Cell weights in the zero-flow gravity example

Both samples use the same four-cell trade table. Unit weights keep every
observation. Setting the observed zero's weight to zero reproduces the loss on
the three retained cells for every border factor and scale. Square-root
rescaling of the observations and predictions gives the weighted profile
identity from the existing unweighted result.
-/

@[expose] public section
noncomputable section

open MathEconLib.Statistics.ProfiledLevelNLS

namespace MathEconLib.Examples.Econometrics.GravityLevelNLS

/-- The sum of squared observation residuals with cell weights. -/
def weightedRSS (w : Fin 4 → ℝ) (p : Border × ℝ) : ℝ :=
  ∑ i, w i * (data i - p.2 * shape p.1 i) ^ 2

/-- The weights for omitting the observed zero. -/
def dropZeroWeights : Fin 4 → ℝ := ![1, 0, 1, 1]

/-- The observations rescaled by the square roots of their weights. -/
def rescaledData (w : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  Real.sqrt (w i) * data i

/-- The observation predictions rescaled by the square roots of their weights. -/
def rescaledShape (w : Fin 4 → ℝ) (b : Border) (i : Fin 4) : ℝ :=
  Real.sqrt (w i) * shape b i

/-- With nonnegative weights, rescaling reduces the weighted loss to ordinary RSS. -/
theorem weightedRSS_eq_levelRSS (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (p : Border × ℝ) :
    weightedRSS w p = levelRSS (rescaledData w) (rescaledShape w) p := by
  simp only [weightedRSS, levelRSS, rescaledData, rescaledShape]
  apply Finset.sum_congr rfl
  intro i _
  calc
    w i * (data i - p.2 * shape p.1 i) ^ 2 =
        (Real.sqrt (w i) * (data i - p.2 * shape p.1 i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hw i)]
    _ = _ := by ring

/-- The profiled identity for the weighted observation equation. -/
theorem weightedRSS_profile_identity (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (p : Border × ℝ)
    (hn : levelShapeNormSq (rescaledShape w) p.1 ≠ 0) :
    weightedRSS w p =
      profiledLevelRSS (rescaledData w) (rescaledShape w) p.1 +
        levelShapeNormSq (rescaledShape w) p.1 *
          (p.2 - levelOptimalScale (rescaledData w) (rescaledShape w) p.1) ^ 2 :=
  (weightedRSS_eq_levelRSS w hw p).trans
    (levelRSS_profile_identity (rescaledData w) (rescaledShape w) p hn)

/-- Giving every cell unit weight recovers the full-sample criterion. -/
theorem weightedRSS_allCells (p : Border × ℝ) :
    weightedRSS (fun _ => 1) p = levelRSS data shape p := by
  simp [weightedRSS, levelRSS]

/-- Giving the observed zero weight zero recovers the three-cell criterion. -/
theorem weightedRSS_dropZeroCell (p : Border × ℝ) :
    weightedRSS dropZeroWeights p = levelRSS positiveData positiveShape p := by
  simp [weightedRSS, dropZeroWeights, levelRSS, positiveData, positiveShape, retained,
    Fin.sum_univ_succ]

/-- Unit weights give the same exact fit as the original full-sample calculation. -/
theorem weighted_with_zero_exact (p : Border × ℝ) :
    (0 < p.2 ∧ ∀ q : Border × ℝ, 0 < q.2 →
      weightedRSS (fun _ => 1) p ≤ weightedRSS (fun _ => 1) q) ↔ p = (withZero, 1) := by
  simpa only [weightedRSS_allCells] using with_zero_exact p

/-- Omitting the observed zero via its weight gives the same exact retained-cell fit. -/
theorem weighted_without_zero_exact (p : Border × ℝ) :
    (0 < p.2 ∧ ∀ q : Border × ℝ, 0 < q.2 →
      weightedRSS dropZeroWeights p ≤ weightedRSS dropZeroWeights q) ↔ p = (withoutZero, 4 / 3) := by
  simpa only [weightedRSS_dropZeroCell] using without_zero_exact p

end MathEconLib.Examples.Econometrics.GravityLevelNLS
