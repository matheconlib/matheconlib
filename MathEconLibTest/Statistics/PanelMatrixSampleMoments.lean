/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Statistics.Panel.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalized sample moments in a balanced panel

The two units have the same target path `(0, 2)` and outcome paths `(1, 9)` and `(3, 7)`.
Dividing the within Gram and cross-product by two gives sample moments `2` and `6`.
The regression with an intercept and all unit dummies has target coefficient set `{3}`.
-/

set_option linter.privateModule false

open Matrix MathEconLib.Statistics.LinearRegression MathEconLib.Statistics.Panel
open scoped Matrix

namespace PanelMatrixSampleMoments

section Signature

variable {R I K : Type*} [Fintype R] [Fintype K] [DecidableEq I] [DecidableEq K]

example (unit : R → I) {X W : Matrix R K ℝ} {y v : EuclideanSpace ℝ R}
    (hW : ∀ b r, W.toEuclideanLin b r =
      X.toEuclideanLin b r - unitMean unit (X.toEuclideanLin b) (unit r))
    (hv : ∀ r, v r = y r - unitMean unit y (unit r))
    (G : Matrix K K ℝ) (q : K → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hGram : Wᵀ * W = s • G) (hCross : Wᵀ *ᵥ v.ofLp = s • q) (hG : IsUnit G.det) :
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod X.toEuclideanLin) y =
      {WithLp.toLp 2 (G⁻¹ *ᵥ q)} :=
  image_snd_leastSquaresCoeffs_controls_eq_singleton_of_sampleMoments unit
    hW hv G q hs hGram hCross hG

end Signature

private abbrev Row := Fin 2 × Fin 2

private def target : Matrix Row (Fin 1) ℝ := fun r _ ↦ ![0, 2] r.2

private def demeanedTarget : Matrix Row (Fin 1) ℝ := fun r _ ↦ ![-1, 1] r.2

private noncomputable def outcome : EuclideanSpace ℝ Row :=
  WithLp.toLp 2 fun r ↦ !![1, 9; 3, 7] r.1 r.2

private noncomputable def demeanedOutcome : EuclideanSpace ℝ Row :=
  WithLp.toLp 2 fun r ↦ !![-4, 4; -2, 2] r.1 r.2

private theorem demeanedTarget_apply (b : EuclideanSpace ℝ (Fin 1)) (r : Row) :
    demeanedTarget.toEuclideanLin b r =
      target.toEuclideanLin b r - unitMean Prod.fst (target.toEuclideanLin b) r.1 := by
  rcases r with ⟨i, t⟩
  rw [unitMean_fst]
  change (demeanedTarget *ᵥ b.ofLp) (i, t) = (target *ᵥ b.ofLp) (i, t) -
    (∑ u, (target *ᵥ b.ofLp) (i, u)) / Fintype.card (Fin 2)
  fin_cases t <;> norm_num [demeanedTarget, target, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem demeanedOutcome_apply (r : Row) :
    demeanedOutcome r = outcome r - unitMean Prod.fst outcome r.1 := by
  rcases r with ⟨i, t⟩
  rw [unitMean_fst]
  fin_cases i <;> fin_cases t <;>
    norm_num [outcome, demeanedOutcome, Fin.sum_univ_two]

private theorem sampleGram : demeanedTargetᵀ * demeanedTarget = (2 : ℝ) • !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [demeanedTarget, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem sampleCross : demeanedTargetᵀ *ᵥ demeanedOutcome.ofLp = (2 : ℝ) • ![6] := by
  funext i
  fin_cases i
  norm_num [demeanedTarget, demeanedOutcome, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- The normalized moments give the entire target coefficient set of the joint fit. -/
theorem slope :
    Prod.snd '' leastSquaresCoeffs
      ((controls (Prod.fst : Row → Fin 2)).coprod target.toEuclideanLin) outcome =
      {WithLp.toLp 2 (![3] : Fin 1 → ℝ)} := by
  have hG : IsUnit (!![2] : Matrix (Fin 1) (Fin 1) ℝ).det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    norm_num
  rw [image_snd_leastSquaresCoeffs_controls_eq_singleton_of_sampleMoments Prod.fst
    demeanedTarget_apply demeanedOutcome_apply !![2] ![6] (by norm_num : (2 : ℝ) ≠ 0)
    sampleGram sampleCross hG, Matrix.inv_subsingleton, Matrix.diagonal_fin_one]
  congr 2
  funext i
  fin_cases i
  norm_num [Matrix.mulVec, dotProduct, Ring.inverse_eq_inv]

end PanelMatrixSampleMoments
