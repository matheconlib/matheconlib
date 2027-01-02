/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Statements for prediction ranges and bounds through the public import
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Statistics.SimplexLeastSquares

namespace SimplexPredictionBoundsPublicImportTest

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : E} {c r : ι → ℝ} {w v : FinDist ι} {z : ι → ℝ}

example {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [ContinuousAdd F]
    [ContinuousSMul ℝ F] (f : ι → F) :
    Continuous (fun d : FinDist ι ↦ d.expect f) :=
  FinDist.continuous_expect f

example {K : Set (FinDist ι)} (hn : K.Nonempty) (hk : IsCompact K)
    (hm : ∀ u ∈ K, ∀ v ∈ K, ∀ t : unitInterval, FinDist.mixture t u v ∈ K) (z : ι → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ (fun d : FinDist ι ↦ d.expect z) '' K = Set.Icc lo hi :=
  FinDist.exists_expect_range_eq_Icc hn hk hm z

example (hr : ∀ i, 0 ≤ r i) (a v : FinDist ι) :
    loss x y c r a + (v.expect (partialDeriv x y c r a) - a.expect (partialDeriv x y c r a)) ≤
      loss x y c r v :=
  loss_add_expect_sub_le hr a v

example (hr : ∀ i, 0 ≤ r i) (t : unitInterval) (u v : FinDist ι) :
    loss x y c r (FinDist.mixture t u v) ≤
      (t : ℝ) * loss x y c r u + (1 - (t : ℝ)) * loss x y c r v :=
  loss_mixture_le hr t u v

example (hr : ∀ i, 0 ≤ r i) (w : FinDist ι) (z : ι → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ (fun v : FinDist ι ↦ v.expect z) ''
      {v | loss x y c r v ≤ loss x y c r w} = Set.Icc lo hi :=
  exists_prediction_range hr w z

example {τ : ℝ} (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ τ)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, z i ≤ b + μ * partialDeriv x y c r a i) :
    v.expect z ≤ b + μ * (τ - loss x y c r a +
      a.expect (partialDeriv x y c r a)) :=
  expect_le_of_loss_le_threshold hr hv a hμ hz

example {τ : ℝ} (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ τ)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, b - μ * partialDeriv x y c r a i ≤ z i) :
    b - μ * (τ - loss x y c r a + a.expect (partialDeriv x y c r a)) ≤
      v.expect z :=
  le_expect_of_loss_le_threshold hr hv a hμ hz

example {τ : ℝ} (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ τ)
    (aₗ aᵤ : FinDist ι) {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hl : ∀ i, l - μ * partialDeriv x y c r aₗ i ≤ z i)
    (hu : ∀ i, z i ≤ u + ν * partialDeriv x y c r aᵤ i) :
    v.expect z ∈ Set.Icc
      (l - μ * (τ - loss x y c r aₗ + aₗ.expect (partialDeriv x y c r aₗ)))
      (u + ν * (τ - loss x y c r aᵤ + aᵤ.expect (partialDeriv x y c r aᵤ))) :=
  expect_mem_Icc_of_loss_le_threshold hr hv aₗ aᵤ hμ hν hl hu

example (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ loss x y c r w)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, z i ≤ b + μ * partialDeriv x y c r a i) :
    v.expect z ≤ b + μ * (loss x y c r w - loss x y c r a +
      a.expect (partialDeriv x y c r a)) :=
  expect_le_of_loss_le hr hv a hμ hz

example (hr : ∀ i, 0 ≤ r i) (hv : loss x y c r v ≤ loss x y c r w)
    (a : FinDist ι) {b μ : ℝ} (hμ : 0 ≤ μ) (hz : ∀ i, b - μ * partialDeriv x y c r a i ≤ z i) :
    b - μ * (loss x y c r w - loss x y c r a + a.expect (partialDeriv x y c r a)) ≤
      v.expect z :=
  le_expect_of_loss_le hr hv a hμ hz

example (hr : ∀ i, 0 ≤ r i) (hv : ∀ u, loss x y c r v ≤ loss x y c r u)
    (w aₗ aᵤ : FinDist ι) {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hl : ∀ i, l - μ * partialDeriv x y c r aₗ i ≤ z i)
    (hu : ∀ i, z i ≤ u + ν * partialDeriv x y c r aᵤ i) :
    v.expect z ∈ Set.Icc
      (l - μ * (loss x y c r w - loss x y c r aₗ + aₗ.expect (partialDeriv x y c r aₗ)))
      (u + ν * (loss x y c r w - loss x y c r aᵤ + aᵤ.expect (partialDeriv x y c r aᵤ))) :=
  expect_mem_Icc_of_forall_loss_le hr hv w aₗ aᵤ hμ hν hl hu

end SimplexPredictionBoundsPublicImportTest
