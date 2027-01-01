/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Statistics.LinearRegression.Matrix
public import MathEconLib.Statistics.Panel

/-!
# Within regression from normalized sample moments

The normalized within Gram matrix and cross-product give the unique target coefficient when
the normalized Gram is nonsingular. Dividing both products by the same nonzero scalar leaves
the normal equations unchanged. The panel within theorem then identifies the target set of
the joint regression, which allows redundant controls.

This is the finite-sample step of Tetsuya Kaji's
[`withinCoefficient_eq_leastSquares`](
https://github.com/kajitetsuya/lean-econometrics/blob/c6ca66fbf6e80dded9e7483e73a7a3b372ddd8cd/Econometrics/Estimation/PanelConsistency.lean#L55-L95)
in *lean-econometrics*. The stacked balanced sample there uses the number of units as the
common scale. The statement here allows an arbitrary finite row-to-unit map.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace MathEconLib.Statistics.Panel

open LinearRegression

variable {R I K : Type*} [Fintype R] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq K] in
/-- Scaling both sides of the normal equations preserves their solution set. -/
private theorem scaled_mulVec_eq_iff (G : Matrix K K ℝ) (b q : K → ℝ) {s : ℝ}
    (hs : s ≠ 0) : (s • G) *ᵥ b = s • q ↔ G *ᵥ b = q := by
  rw [Matrix.smul_mulVec, smul_right_inj hs]

/-- If the within Gram and cross-product equal a common nonzero multiple of the sample
moments `G` and `q`, the minimizing target coefficients of the joint regression form a
singleton given by `G⁻¹ *ᵥ q`, provided `G` is nonsingular. -/
theorem image_snd_leastSquaresCoeffs_controls_eq_singleton_of_sampleMoments
    (unit : R → I) {X W : Matrix R K ℝ} {y v : EuclideanSpace ℝ R}
    (hW : ∀ b r, W.toEuclideanLin b r =
      X.toEuclideanLin b r - unitMean unit (X.toEuclideanLin b) (unit r))
    (hv : ∀ r, v r = y r - unitMean unit y (unit r))
    (G : Matrix K K ℝ) (q : K → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hGram : Wᵀ * W = s • G) (hCross : Wᵀ *ᵥ v.ofLp = s • q) (hG : IsUnit G.det) :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X.toEuclideanLin) y =
      {WithLp.toLp 2 (G⁻¹ *ᵥ q)} := by
  have hInj : Function.Injective W.toEuclideanLin := by
    intro a b hab
    apply WithLp.ofLp_injective
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).2 hG)
    have h := congrArg (fun z : EuclideanSpace ℝ R ↦ Wᵀ *ᵥ z.ofLp) hab
    change Wᵀ *ᵥ (W *ᵥ a.ofLp) = Wᵀ *ᵥ (W *ᵥ b.ofLp) at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGram, Matrix.smul_mulVec s G b.ofLp] at h
    exact (scaled_mulVec_eq_iff G _ _ hs).1 h
  have hInv : (s • G)⁻¹ = s⁻¹ • G⁻¹ := Matrix.inv_smul' G (Units.mk0 s hs) hG
  rw [image_snd_leastSquaresCoeffs_controls unit hW hv,
    leastSquaresCoeffs_toEuclideanLin_eq_singleton W hInj, hGram, hCross, hInv,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]

end MathEconLib.Statistics.Panel
