/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.FiberMoments

/-!
# Coarsening occupational data with finite-distribution fiber moments

The normalized between-occupation variance drops strictly if a pooled label hides two
occupied jobs with different group shares. An empty job with a different share does
not suffice. The last example uses the share itself as the common schedule.
-/

open MathEconLib.Probability

variable {J K : Type*} [Fintype J] (μ : FinDist J) [Fintype K] [DecidableEq K]
  (c : J → K) (p : J → ℝ)

example (hr : 0 < μ.expect p) (hu : μ.expect p < 1)
    {i j : J} (hi : 0 < μ.pmf i) (hj : 0 < μ.pmf j) (hc : c i = c j) (hne : p i ≠ p j) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    ((μ.map c).expect (fun k ↦ P k ^ 2) - r ^ 2) / (r * (1 - r)) <
      (μ.expect (fun j ↦ p j ^ 2) - r ^ 2) / (r * (1 - r)) := by
  intro r P
  apply div_lt_div_of_pos_right _ (mul_pos hr (sub_pos.mpr hu))
  apply sub_lt_sub_right
  exact lt_of_le_of_ne (μ.expect_sq_fiberMean_le c p)
    (fun h ↦ hne ((μ.expect_sq_fiberMean_eq_iff c p).mp h i j hi hj hc))

example (s : Bool → ℝ) :
    let d := FinDist.pure true
    let f := fun _ : Bool ↦ false
    (d.map f).expect (fun k ↦ ((d.conditionalOnOrSelf {j | f j = k}).expect s) ^ 2) =
      d.expect (fun j ↦ s j ^ 2) := by
  intro d f
  apply (d.expect_sq_fiberMean_eq_iff f s).mpr
  intro i j hi hj _
  cases i <;> cases j <;> simp_all [d]

example (hr : 0 < μ.expect p) (hu : μ.expect p < 1) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    (μ.expect (fun j ↦ p j ^ 2) / r -
      μ.expect (fun j ↦ (1 - p j) * p j) / (1 - r)) -
      ((μ.map c).expect (fun k ↦ P k ^ 2) / r -
        (μ.map c).expect (fun k ↦ (1 - P k) * P k) / (1 - r)) =
      μ.expect (fun j ↦ (p j - P (c j)) ^ 2) / (r * (1 - r)) := by
  simpa only [sq] using μ.groupMeanGap_sub_fiberMean c p p hr hu
