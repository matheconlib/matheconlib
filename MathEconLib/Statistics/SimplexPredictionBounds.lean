/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexLeastSquares
import Mathlib.Tactic.Linarith

/-!
# Prediction bounds from a reported simplex fit

A solver reports weights `w`. Every optimum, and every improvement on that report, lies in the
sublevel set cut out by its loss. To bound a later prediction `v.expect z`, linearize the loss
at any anchor `a`. The loss at the report bounds the average derivative at the anchor when
averaged using `v`. Coordinate bounds on `z` then give valid outer bounds on the prediction.

The two ends can use different anchors and nonnegative multipliers. Neither certificate requires
an exact optimizer, a strictly positive ridge, or a relation between the predictors and `z`.
The bounds need not be sharp. Both one-sided bounds also take an arbitrary upper threshold
on loss. The threshold can come from evaluating a more detailed model.

This develops Tetsuya Kaji's suggestion for certifying estimates from approximate fits in
[the simplex least-squares design][proposal].

[proposal]: https://github.com/matheconlib/matheconlib/issues/2143#issuecomment-8295396836
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Statistics.SimplexLeastSquares

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : E} {c r : ι → ℝ} {w v : FinDist ι} {z : ι → ℝ}

/-- The affine approximation at the anchor is a lower bound on the loss. -/
theorem loss_add_expect_sub_le (hr : ∀ i, 0 ≤ r i) (a v : FinDist ι) :
    loss x y c r a + (v.expect (partialDeriv x y c r a) - a.expect (partialDeriv x y c r a)) ≤
      loss x y c r v := by
  have hq : 0 ≤ ‖v.expect x - a.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - a.pmf i) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (sq_nonneg _))
  linarith only [loss_sub_loss (x := x) (y := y) (c := c) (r := r) a v, hq]

private theorem expect_partialDeriv_le_of_loss_le {τ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : loss x y c r v ≤ τ) (a : FinDist ι) :
    v.expect (partialDeriv x y c r a) ≤
      τ - loss x y c r a + a.expect (partialDeriv x y c r a) := by
  linarith only [(loss_add_expect_sub_le hr a v).trans hv]

/-- A coordinate upper bound using the derivative at `a` certifies an upper prediction bound
for every choice of weights with loss at most `τ`. -/
theorem expect_le_of_loss_le_threshold {τ : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ τ)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, z i ≤ b + μ * partialDeriv x y c r a i) :
    v.expect z ≤ b + μ * (τ - loss x y c r a +
      a.expect (partialDeriv x y c r a)) := by
  calc
    v.expect z ≤ v.expect (fun i ↦ b + μ * partialDeriv x y c r a i) := v.expect_mono _ _ hz
    _ = b + μ * v.expect (partialDeriv x y c r a) := by
      rw [FinDist.expect_const_add]
      exact congrArg (b + ·) (v.expect_smul μ (partialDeriv x y c r a))
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (expect_partialDeriv_le_of_loss_le hr hv a) hμ)

/-- A coordinate lower bound using the derivative at `a` certifies a lower prediction bound
for every choice of weights with loss at most `τ`. -/
theorem le_expect_of_loss_le_threshold {τ : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ τ)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, b - μ * partialDeriv x y c r a i ≤ z i) :
    b - μ * (τ - loss x y c r a + a.expect (partialDeriv x y c r a)) ≤
      v.expect z := by
  calc
    _ ≤ b - μ * v.expect (partialDeriv x y c r a) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (expect_partialDeriv_le_of_loss_le hr hv a) hμ) _
    _ = v.expect (fun i ↦ b - μ * partialDeriv x y c r a i) := by
      rw [FinDist.expect_sub, FinDist.expect_const]
      exact congrArg (b - ·) (v.expect_smul μ (partialDeriv x y c r a)).symm
    _ ≤ v.expect z := v.expect_mono _ _ hz

/-- Independent lower and upper certificates for any weights with loss at most `τ`. -/
theorem expect_mem_Icc_of_loss_le_threshold {τ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : loss x y c r v ≤ τ) (aₗ aᵤ : FinDist ι)
    {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hl : ∀ i, l - μ * partialDeriv x y c r aₗ i ≤ z i)
    (hu : ∀ i, z i ≤ u + ν * partialDeriv x y c r aᵤ i) :
    v.expect z ∈ Set.Icc
      (l - μ * (τ - loss x y c r aₗ + aₗ.expect (partialDeriv x y c r aₗ)))
      (u + ν * (τ - loss x y c r aᵤ + aᵤ.expect (partialDeriv x y c r aᵤ))) :=
  ⟨le_expect_of_loss_le_threshold hr hv aₗ hμ hl,
    expect_le_of_loss_le_threshold hr hv aᵤ hν hu⟩

/-- A coordinate upper bound using the derivative at `a` certifies an upper prediction bound
for every choice of weights with loss no larger than the report's. -/
theorem expect_le_of_loss_le (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ loss x y c r w)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, z i ≤ b + μ * partialDeriv x y c r a i) :
    v.expect z ≤ b + μ * (loss x y c r w - loss x y c r a +
      a.expect (partialDeriv x y c r a)) :=
  expect_le_of_loss_le_threshold hr hv a hμ hz

/-- A coordinate lower bound using the derivative at `a` certifies a lower prediction bound
for every choice of weights with loss no larger than the report's. -/
theorem le_expect_of_loss_le (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ loss x y c r w)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, b - μ * partialDeriv x y c r a i ≤ z i) :
    b - μ * (loss x y c r w - loss x y c r a + a.expect (partialDeriv x y c r a)) ≤
      v.expect z :=
  le_expect_of_loss_le_threshold hr hv a hμ hz

/-- Two independently chosen certificates enclose the predictions of all exact minimizers,
including when the fitted weights are not unique. -/
theorem expect_mem_Icc_of_forall_loss_le (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ u, loss x y c r v ≤ loss x y c r u) (w aₗ aᵤ : FinDist ι)
    {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hl : ∀ i, l - μ * partialDeriv x y c r aₗ i ≤ z i)
    (hu : ∀ i, z i ≤ u + ν * partialDeriv x y c r aᵤ i) :
    v.expect z ∈ Set.Icc
      (l - μ * (loss x y c r w - loss x y c r aₗ + aₗ.expect (partialDeriv x y c r aₗ)))
      (u + ν * (loss x y c r w - loss x y c r aᵤ + aᵤ.expect (partialDeriv x y c r aᵤ))) :=
  expect_mem_Icc_of_loss_le_threshold hr (hv w) aₗ aᵤ hμ hν hl hu

end MathEconLib.Statistics.SimplexLeastSquares
