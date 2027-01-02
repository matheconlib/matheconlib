/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexPredictionBounds
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCompression

/-!
# Post-treatment predictions from a compressed rank grid

Suppose a donor-weight report is evaluated once on the full rank grid. To bound a later
outcome for *every* full-grid fit, one can evaluate the loss and gradient at two anchors
using only the bin averages. The full-grid loss of the report bounds the compressed loss
of each fit, even if a fit has a larger compressed loss than the report.

The later outcome can be a single post-treatment quantile or a scalar contrast. Different
ranks may attain their bounds at different weights. The bounds make no identification claim.

The criterion is the finite-grid version of Florian F. Gunsilius (2023),
[Distributional Synthetic Controls](https://doi.org/10.3982/ECTA18260).
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Statistics

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K B : Type*} [Fintype C] [Fintype K] [Fintype B]

/-- Two coordinate checks on the compressed grid enclose the later prediction of every
full-grid improvement on the report, including all full-grid minimizers. -/
theorem prediction_mem_Icc_of_compressed (π : FinDist B) (r : B → FinDist K)
    (x : C → K → ℝ) (y : K → ℝ) (w v : FinDist C)
    (hv : loss (FinDist.finMixture π r) x y v ≤ loss (FinDist.finMixture π r) x y w)
    (z : C → ℝ) (aₗ aᵤ : FinDist C) {l u μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hl : ∀ i, l - μ * gradient π (compressedX r x) (compressedY r y) aₗ i ≤ z i)
    (hu : ∀ i, z i ≤ u + ν * gradient π (compressedX r x) (compressedY r y) aᵤ i) :
    let L := loss (FinDist.finMixture π r) x y w
    let F := loss π (compressedX r x) (compressedY r y)
    let g := gradient π (compressedX r x) (compressedY r y)
    v.expect z ∈ Set.Icc (l - μ * (L - F aₗ + aₗ.expect (g aₗ)))
      (u + ν * (L - F aᵤ + aᵤ.expect (g aᵤ))) := by
  have h := (compressed_loss_le π r x y v).trans hv
  dsimp only
  rw [loss_eq_simplex π] at h
  simp only [loss_eq_simplex π, gradient_eq_partialDeriv] at hl hu ⊢
  exact SimplexLeastSquares.expect_mem_Icc_of_loss_le_threshold
    (fun _ ↦ le_rfl) h aₗ aᵤ hμ hν hl hu

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
