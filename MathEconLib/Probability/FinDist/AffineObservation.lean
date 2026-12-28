/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.ObservableMixture
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine observations of finite mixtures

Affine observations preserve one common lottery across all coordinates.
Coordinate omission and grouping are special cases of the measurement matrix.
Observable membership is equivalent to a full mixture lifting the observation,
and to the support inequalities obtained by transposing observable weights.
All index types may be empty. The module specializes `FinDist.map_expect` and
`FinDist.exists_expect_comp_eq_iff` to a matrix measurement with offset.

## References and provenance

The convex support argument is inherited from
`MathEconLib.Probability.FinDist.ObservableMixture`; see its reference to
R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton University Press.
[Publisher](https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf).
Only finite affine measurements are treated here.

Ported from Victor H. Aguiar's finite random-utility development,
module `FiniteAffineHV`.
-/

@[expose] public section

open scoped BigOperators Matrix
open MathEconLib.Probability

namespace MathEconLib.Probability.FiniteMixture.Affine

variable {I E K : Type*} [Fintype I] [Fintype E] [Fintype K]

/-- A matrix measurement with an additive offset, bundled as an affine map. -/
def observe (A : Matrix K E ℝ) (b : K → ℝ) : (E → ℝ) →ᵃ[ℝ] (K → ℝ) :=
  AffineMap.const ℝ _ b + A.mulVecLin.toAffineMap

omit [Fintype K] in
/-- Evaluating the bundled observation gives the usual matrix-vector formula. -/
@[simp] lemma observe_apply (A : Matrix K E ℝ) (b : K → ℝ) (x : E → ℝ) :
    observe A b x = b + A *ᵥ x := rfl

/-- The score on an observation pulls back along its measurement matrix. -/
lemma dot_observe (A : Matrix K E ℝ) (b w : K → ℝ) (x : E → ℝ) :
    dotProduct w (observe A b x) = dotProduct w b + dotProduct (w ᵥ* A) x := by
  change dotProduct w (b + A *ᵥ x) = _
  rw [dotProduct_add, Matrix.dotProduct_mulVec]

omit [Fintype K] in
/-- A matrix measurement commutes with expectation under the same lottery. -/
lemma observe_mixture (A : Matrix K E ℝ) (b : K → ℝ) (v : I → E → ℝ) (μ : FinDist I) :
    observe A b (μ.expect v) = μ.expect (fun i => observe A b (v i)) :=
  FinDist.map_expect (observe A b) μ v

omit [Fintype K] in
/-- A vector of observed means can be lifted to a vector of full means. -/
theorem isMixture_observe_iff (v : I → E → ℝ) (A : Matrix K E ℝ)
    (b y : K → ℝ) :
    FiniteMixture.IsMixture (fun i => observe A b (v i)) y ↔
      ∃ x : E → ℝ, FiniteMixture.IsMixture v x ∧ y = observe A b x := by
  simp_rw [FiniteMixture.isMixture_iff_exists_expect_eq]
  exact (FinDist.exists_expect_comp_eq_iff (observe A b) v y).trans <|
    exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The observable support inequalities use the weights pulled back to full coordinates. -/
theorem isMixture_observe_iff_scores (v : I → E → ℝ) (A : Matrix K E ℝ)
    (b y : K → ℝ) :
    FiniteMixture.IsMixture (fun i => observe A b (v i)) y ↔
      ∀ w : K → ℝ, ∃ i, dotProduct w y ≤ dotProduct w b + dotProduct (w ᵥ* A) (v i) := by
  rw [FiniteMixture.isMixture_iff_forall_exists_dot_ge]
  simp_rw [dot_observe]

end MathEconLib.Probability.FiniteMixture.Affine
