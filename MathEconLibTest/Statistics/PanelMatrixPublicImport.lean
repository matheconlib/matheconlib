/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Statistics.LinearRegression.Matrix
import MathEconLib.Statistics.Panel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Within regression with a matrix target

The six-row fixture is Tetsuya Kaji's unbalanced panel from
[#1748](https://github.com/matheconlib/matheconlib/pull/1748). Its three units have two, three,
and one observed rows.

The test combines the within theorem with the public matrix theorem
`leastSquaresCoeffs_toEuclideanLin_eq_singleton`. It uses the Gram inverse of the demeaned
target to obtain the singleton slope set `{3}` and checks that the controls are redundant.
-/

set_option linter.privateModule false

open Matrix MathEconLib.Statistics.Panel MathEconLib.Statistics.LinearRegression
open scoped Finset Matrix

namespace PanelMatrixPublicImport

private def unit : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 2]

private def target : Matrix (Fin 6) (Fin 1) ℝ := !![0; 2; 0; 2; 4; 10]

private def demeanedTarget : Matrix (Fin 6) (Fin 1) ℝ := !![-1; 1; -2; 0; 2; 0]

private noncomputable def outcome : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 15, 0, 4, 8, 100]

private noncomputable def demeanedOutcome : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-7, 7, -4, 0, 4, 0]

private theorem sum_unit (f : Fin 6 → ℝ) (i : Fin 3) :
    ∑ r with unit r = i, f r = ![f 0 + f 1, f 2 + f 3 + f 4, f 5] i := by
  rw [Finset.sum_filter]
  fin_cases i <;> simp [unit, Fin.sum_univ_succ]
  ring

private theorem card_unit (i : Fin 3) : #{r | unit r = i} = ![2, 3, 1] i := by
  fin_cases i <;> decide

private theorem demeanedTarget_apply (b : EuclideanSpace ℝ (Fin 1)) (r : Fin 6) :
    demeanedTarget.toEuclideanLin b r =
      target.toEuclideanLin b r - unitMean unit (target.toEuclideanLin b) (unit r) := by
  rw [unitMean, sum_unit, card_unit]
  change (demeanedTarget *ᵥ b.ofLp) r =
    (target *ᵥ b.ofLp) r -
      ![(target *ᵥ b.ofLp) 0 + (target *ᵥ b.ofLp) 1,
        (target *ᵥ b.ofLp) 2 + (target *ᵥ b.ofLp) 3 + (target *ᵥ b.ofLp) 4,
        (target *ᵥ b.ofLp) 5] (unit r) / ↑(![2, 3, 1] (unit r) : ℕ)
  fin_cases r <;> simp [target, demeanedTarget, unit, Matrix.mulVec, dotProduct] <;> ring

private theorem demeanedOutcome_apply (r : Fin 6) :
    demeanedOutcome r = outcome r - unitMean unit outcome (unit r) := by
  rw [unitMean, sum_unit, card_unit]
  fin_cases r <;> norm_num [outcome, demeanedOutcome, unit]

private theorem demeanedTarget_injective : Function.Injective demeanedTarget.toEuclideanLin := by
  intro b b' h
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 1) h
  change (demeanedTarget *ᵥ b.ofLp) 1 = (demeanedTarget *ᵥ b'.ofLp) 1 at h₁
  simpa [demeanedTarget, Matrix.mulVec, dotProduct] using h₁

private theorem demeanedTarget_gram : demeanedTargetᵀ * demeanedTarget = !![10] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [demeanedTarget, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The full regression has redundant controls and target coefficient set `{3}`. -/
example : ¬ Function.Injective (controls unit) ∧
    Prod.snd '' leastSquaresCoeffs ((controls unit).coprod target.toEuclideanLin) outcome =
      {WithLp.toLp 2 (![3] : Fin 1 → ℝ)} := by
  constructor
  · intro hinj
    have hfit : controls unit (1, fun _ ↦ -1) = controls unit 0 := by
      rw [map_zero]
      exact shift_mem_ker unit 1
    have h₀ := congrArg Prod.fst (hinj hfit)
    norm_num at h₀
  · rw [image_snd_leastSquaresCoeffs_controls unit demeanedTarget_apply demeanedOutcome_apply,
      leastSquaresCoeffs_toEuclideanLin_eq_singleton demeanedTarget demeanedTarget_injective,
      demeanedTarget_gram, Matrix.inv_subsingleton, Matrix.diagonal_fin_one]
    congr 2
    funext i
    fin_cases i
    norm_num [demeanedTarget, demeanedOutcome, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Ring.inverse_eq_inv]

end PanelMatrixPublicImport
