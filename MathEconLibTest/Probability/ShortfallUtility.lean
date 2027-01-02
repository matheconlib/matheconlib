/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.ShortfallUtility
import Mathlib.Tactic.NormNum

/-! # Exact utility reversal and the need for the Lipschitz normalization -/

open MathEconLib.Probability MathEconLib.Probability.FinDist

-- The largest utility advantage of sure 1 over a fair 0/2 lottery is exactly 1/2.
example : IsGreatest {v : ℝ | ∃ u : ℝ → ℝ, Monotone u ∧ ConcaveOn ℝ Set.univ u ∧
    LipschitzWith 1 u ∧ u 1 - (u 2 + u 0) / 2 = v} (1 / 2) := by
  let x := fun _ : Unit ↦ (1 : ℝ)
  let y := fun b : Bool ↦ if b then (2 : ℝ) else 0
  have h := shortfallSlack_isGreatest (FinDist.pure ()) x FinDist.uniform y
  obtain ⟨i, hi⟩ := shortfallSlack_attained (FinDist.pure ()) x FinDist.uniform y
  rw [hi] at h
  have hc (u : ℝ → ℝ) : FinDist.uniform.expect (u ∘ y) = (u 2 + u 0) / 2 := by
    norm_num [expect_eq_sum, Fintype.sum_bool, uniform_pmf, smul_eq_mul, y]
    ring
  simp only [hc, expect_pure, Function.comp_apply, x] at h
  norm_num [expect_eq_sum, Fintype.sum_bool, uniform_pmf, smul_eq_mul, y] at h
  exact h

-- Without normalization, the increasing affine utility z ↦ 2z exceeds the certificate.
example : ∃ u : ℝ → ℝ, Monotone u ∧ ConcaveOn ℝ Set.univ u ∧
    shortfallSlack (FinDist.pure ()) (fun _ ↦ 1) (FinDist.pure ()) (fun _ ↦ 0) <
      u 1 - u 0 := by
  refine ⟨fun z ↦ z + z, fun _ _ h ↦ add_le_add h h,
    (concaveOn_id convex_univ).add (concaveOn_id convex_univ), ?_⟩
  rw [shortfallSlack_const]
  norm_num
