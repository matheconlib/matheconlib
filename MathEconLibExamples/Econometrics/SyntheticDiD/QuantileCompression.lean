/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certificates from a compressed rank grid

A rank law decomposed into weighted bins permits fitting bin-average curves.
The compressed gap plus one full-loss correction bounds full-grid objective
error. The correction is exactly the weighted within-bin residual variance.
No disjointness of the component laws is required.
-/

@[expose] public section

open BigOperators MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K B : Type*} [Fintype C] [Fintype K] [Fintype B]

/-- Donor curves averaged within each component of the rank law. -/
noncomputable def compressedX (r : B → FinDist K) (x : C → K → ℝ) : C → B → ℝ :=
  fun c b ↦ (r b).expect (x c)

/-- Target curve averaged within each component of the rank law. -/
noncomputable def compressedY (r : B → FinDist K) (y : K → ℝ) : B → ℝ :=
  fun b ↦ (r b).expect y

omit [Fintype B] in
/-- Averaging ranks commutes with the common donor-weight prediction. -/
theorem compressed_residual (r : B → FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w : FinDist C) (b : B) :
    barycenter w (compressedX r x) b - compressedY r y b =
      (r b).expect (fun k ↦ barycenter w x k - y k) := by
  rw [FinDist.expect_sub]
  unfold barycenter compressedX compressedY
  rw [exchange_expect w (r b) x]

private theorem variance_eq (q : FinDist K) (f : K → ℝ) :
    q.expect (fun k ↦ (f k - q.expect f)^2) =
      q.expect (fun k ↦ (f k)^2) - (q.expect f)^2 := by
  have he : (fun k ↦ (f k - q.expect f)^2) =
      (fun k ↦ ((f k)^2 - (2 * q.expect f) * f k) + (q.expect f)^2) := by
    funext k
    ring
  have hm (s : ℝ) : q.expect (fun k ↦ s * f k) = s * q.expect f := by
    change q.expect (s • f) = s • q.expect f
    exact q.expect_smul s f
  rw [he, expect_add', FinDist.expect_sub, hm, FinDist.expect_const]
  ring

/-- Fine minus compressed loss is the weighted within-bin residual variance. -/
theorem compression_correction_eq (π : FinDist B) (r : B → FinDist K)
    (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    loss (FinDist.finMixture π r) x y w - loss π (compressedX r x) (compressedY r y) w =
      π.expect (fun b ↦ (r b).expect (fun k ↦
        ((barycenter w x k - y k) -
          (barycenter w (compressedX r x) b - compressedY r y b))^2)) := by
  have hf : loss (FinDist.finMixture π r) x y w =
      π.expect (fun b ↦ (r b).expect (fun k ↦ (barycenter w x k - y k)^2)) := by
    change (FinDist.finMixture π r).expect (fun k ↦ (barycenter w x k - y k)^2) = _
    exact FinDist.expect_finMixture π r _
  have hc : loss π (compressedX r x) (compressedY r y) w =
      π.expect (fun b ↦ ((r b).expect (fun k ↦ barycenter w x k - y k))^2) := by
    change π.expect (fun b ↦ (barycenter w (compressedX r x) b - compressedY r y b)^2) = _
    simp only [compressed_residual]
  rw [hf, hc, ← FinDist.expect_sub]
  apply congrArg π.expect
  funext b
  rw [compressed_residual, variance_eq]

/-- Compression can only reduce squared-error loss at any donor weights. -/
theorem compressed_loss_le (π : FinDist B) (r : B → FinDist K)
    (x : C → K → ℝ) (y : K → ℝ) (w : FinDist C) :
    loss π (compressedX r x) (compressedY r y) w ≤ loss (FinDist.finMixture π r) x y w := by
  apply sub_nonneg.mp
  rw [compression_correction_eq]
  change 0 ≤ ∑ b, π.pmf b * (r b).expect _
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (π.nonneg b)
  change 0 ≤ ∑ k, (r b).pmf k * _
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg ((r b).nonneg k) (sq_nonneg _)

/-- A compressed first-order certificate plus one fine-loss correction controls
improvement against every full-grid comparison fit. -/
theorem loss_gap_le_compressed_gap [Nonempty C]
    (π : FinDist B) (r : B → FinDist K) (x : C → K → ℝ) (y : K → ℝ)
    (w v : FinDist C) :
    loss (FinDist.finMixture π r) x y w - loss (FinDist.finMixture π r) x y v ≤
      gap π (compressedX r x) (compressedY r y) w +
        (loss (FinDist.finMixture π r) x y w -
          loss π (compressedX r x) (compressedY r y) w) := by
  have hg := loss_gap_le_gap π (compressedX r x) (compressedY r y) w v
  have hv := compressed_loss_le π r x y v
  linarith

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
