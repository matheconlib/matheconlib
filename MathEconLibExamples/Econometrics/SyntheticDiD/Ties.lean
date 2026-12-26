/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Fit

/-!
# Ties in unregularized simplex least squares

Although zero-ridge weights need not be unique, all optimal fitted predictions
agree. Fixing one observation as an anchor eliminates the intercept and expresses
the entire optimal weight set by linear equalities on the simplex.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A zero-ridge candidate is optimal exactly when its fitted predictions match
those of an existing optimum. This includes empty observation types. -/
theorem IsFit.zero_iff {x : I → J → ℝ} {y : J → ℝ} {w : FinDist I} {a : ℝ}
    (hw : IsFit x y 0 w a) (v : FinDist I) (b : ℝ) :
    IsFit x y 0 v b ↔ ∀ j, b + v.expect (fun i ↦ x i j) =
      a + w.expect (fun i ↦ x i j) := by
  constructor
  · intro hv
    let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let m := FinDist.mixture t w v
    have he (j : J) :
        (((a + b) / 2 + m.expect (fun i ↦ x i j) - y j)^2) =
        ((a + w.expect (fun i ↦ x i j) - y j)^2) / 2 +
        ((b + v.expect (fun i ↦ x i j) - y j)^2) / 2 -
        ((a + w.expect (fun i ↦ x i j)) -
          (b + v.expect (fun i ↦ x i j)))^2 / 4 := by
      dsimp [m]
      rw [FinDist.expect_mixture]
      simp only [t, smul_eq_mul]
      ring
    have hid : 4 * loss x y 0 m ((a + b) / 2) =
        2 * loss x y 0 w a + 2 * loss x y 0 v b -
        (∑ j, ((a + w.expect (fun i ↦ x i j)) -
          (b + v.expect (fun i ↦ x i j)))^2) := by
      simp only [loss, he, zero_mul, add_zero, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_div]
      ring
    have h1 := hw m ((a + b) / 2)
    have h2 := hv m ((a + b) / 2)
    have hn : 0 ≤ ∑ j, ((a + w.expect (fun i ↦ x i j)) -
        (b + v.expect (fun i ↦ x i j)))^2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz : (∑ j, ((a + w.expect (fun i ↦ x i j)) -
        (b + v.expect (fun i ↦ x i j)))^2) = 0 := by linarith
    intro j
    have hj : ((a + w.expect (fun i ↦ x i j)) -
        (b + v.expect (fun i ↦ x i j)))^2 ≤
        ∑ j, ((a + w.expect (fun i ↦ x i j)) -
          (b + v.expect (fun i ↦ x i j)))^2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg
        ((a + w.expect (fun i ↦ x i k)) - (b + v.expect (fun i ↦ x i k))))
        (Finset.mem_univ j)
    rw [hz] at hj
    nlinarith [sq_nonneg ((a + w.expect (fun i ↦ x i j)) -
      (b + v.expect (fun i ↦ x i j)))]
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
