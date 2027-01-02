/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Statistics.SimplexPredictionBounds
import Mathlib.Tactic.NormNum

/-!
# Two-donor prediction bounds

A tie in pretreatment predictors permits every later prediction between zero and one.
With distinct predictors, a report at three quarters certifies an interval of width one half
by using two different anchors and a positive multiplier for each bound.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Statistics.SimplexLeastSquares

namespace SimplexPredictionBoundsTest

private def outcome (i : Bool) : ℝ := if i then 1 else 0

private noncomputable def blend (t : unitInterval) : FinDist Bool :=
  FinDist.mixture t (FinDist.pure true) (FinDist.pure false)

private theorem blend_expect (t : unitInterval) : (blend t).expect outcome = t := by
  simp [blend, FinDist.expect_mixture, FinDist.expect_pure, outcome, smul_eq_mul]

-- All weights minimize the loss with two identical predictors, but later outcomes differ.
example : (fun v : FinDist Bool ↦ v.expect outcome) ''
    {v | ∀ u : FinDist Bool, loss (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ 0) 0 v ≤
      loss (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ 0) 0 u} =
      Set.Icc (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨v, _, rfl⟩
    refine ⟨v.expect_nonneg _ fun i ↦ by cases i <;> simp [outcome], ?_⟩
    rw [← v.expect_const (1 : ℝ)]
    exact v.expect_mono _ _ fun i ↦ by cases i <;> simp [outcome]
  · intro ht
    refine ⟨blend ⟨t, ht⟩, ?_, blend_expect _⟩
    intro u
    simp [loss, FinDist.expect_const]

private noncomputable def left : FinDist Bool := blend ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def right : FinDist Bool := blend ⟨3 / 4, by norm_num, by norm_num⟩

-- For a target of one half, certify every improvement on the three-quarter report.
example (v : FinDist Bool) (hv : loss outcome (1 / 2) 0 0 v ≤ loss outcome (1 / 2) 0 0 right) :
    v.expect outcome ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hl : ∀ i, 0 - 2 * partialDeriv outcome (1 / 2) 0 0 left i ≤ outcome i := by
    intro i
    cases i <;> norm_num [partialDeriv, left, blend_expect, Real.inner_apply, outcome]
  have hu : ∀ i, outcome i ≤ 0 + 2 * partialDeriv outcome (1 / 2) 0 0 right i := by
    intro i
    cases i <;> norm_num [partialDeriv, right, blend_expect, Real.inner_apply, outcome]
  have h₁ := le_expect_of_loss_le (fun _ ↦ le_rfl) hv left zero_le_two hl
  have h₂ := expect_le_of_loss_le (fun _ ↦ le_rfl) hv right zero_le_two hu
  norm_num [loss, partialDeriv, Real.inner_apply, Real.norm_eq_abs, left, right, blend,
    FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, outcome] at h₁ h₂
  exact ⟨h₁, h₂⟩

end SimplexPredictionBoundsTest
