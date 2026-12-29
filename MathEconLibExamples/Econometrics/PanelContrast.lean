/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Identification.Linear
import MathEconLib.Statistics.Panel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifying contrasts in a fixed-effects panel

The first unit is observed three times and the second once. The two target regressors are
`(0, 1, 2, 10)` and `(0, 0, 0, 1)`, and the outcome is `(2, 1, 6, 9)`. The second regressor
is constant within each unit. The within fit determines the first coefficient to be 2
and leaves the second free. A contrast `u * b₁ + v * b₂` is therefore determined by the
observed within fit exactly when `v = 0`.
-/

-- The maps belong to this worked example.
set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Statistics.LinearRegression
  MathEconLib.Statistics.Panel
open scoped Finset

namespace MathEconLib.Examples.Econometrics.PanelContrast

noncomputable section

private def unit : Fin 4 → Fin 2 := ![0, 0, 0, 1]

private def twoColumns (x g : Fin 4 → ℝ) : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun b := WithLp.toLp 2 fun r ↦ b.1 * x r + b.2 * g r
  map_add' b c := by ext; simp; ring
  map_smul' c b := by ext; simp; ring

private def design := twoColumns ![0, 1, 2, 10] ![0, 0, 0, 1]
private def withinDesign := twoColumns ![-1, 0, 1, 0] 0
private def outcome : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 6, 9]
private def withinOutcome : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-1, -2, 3, 0]

private theorem sum_fiber (f : Fin 4 → ℝ) (r : Fin 4) :
    (∑ s with unit s = unit r, f s) = if r = 3 then f 3 else f 0 + f 1 + f 2 := by
  rw [Finset.sum_filter]
  fin_cases r <;> simp [unit, Fin.sum_univ_succ] <;> ring

private theorem card_fiber (r : Fin 4) : #{s | unit s = unit r} = if r = 3 then 1 else 3 := by
  fin_cases r <;> decide

private theorem withinDesign_apply (b : ℝ × ℝ) (r : Fin 4) :
    withinDesign b r = design b r - unitMean unit (design b) (unit r) := by
  rw [unitMean, sum_fiber, card_fiber]
  fin_cases r <;> simp [design, withinDesign, twoColumns] <;> ring

private theorem withinOutcome_apply (r : Fin 4) :
    withinOutcome r = outcome r - unitMean unit outcome (unit r) := by
  rw [unitMean, sum_fiber, card_fiber]
  fin_cases r <;> norm_num [withinOutcome, outcome]

private def targetCoeffs : Set (ℝ × ℝ) :=
  Prod.snd '' leastSquaresCoeffs ((controls unit).coprod design) outcome

private def withinFit : EuclideanSpace ℝ (Fin 4) := withinDesign (2, 0)

private theorem within_solution : IsLeastSquaresCoeff withinDesign withinOutcome (2, 0) := by
  rw [IsLeastSquaresCoeff, Submodule.mem_orthogonal']
  rintro _ ⟨c, rfl⟩
  norm_num [withinDesign, withinOutcome, twoColumns, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem targetCoeffs_eq_fiber : targetCoeffs = withinDesign ⁻¹' {withinFit} := by
  rw [targetCoeffs, image_snd_leastSquaresCoeffs_controls unit withinDesign_apply
    withinOutcome_apply]
  ext b
  change IsLeastSquaresCoeff withinDesign withinOutcome b ↔ withinDesign b = withinFit
  constructor
  · intro h
    exact fitted_eq_of_isLeastSquaresCoeff h within_solution
  · intro h
    rw [IsLeastSquaresCoeff, h]
    exact within_solution

private theorem withinDesign_eq_iff (b b' : ℝ × ℝ) :
    withinDesign b = withinDesign b' ↔ b.1 = b'.1 := by
  constructor
  · intro h
    simpa [withinDesign, twoColumns] using
      congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) h
  · intro h
    ext r
    simp [withinDesign, twoColumns, h]

/-- The full regression determines the first coefficient and leaves the second unrestricted. -/
example (b : ℝ × ℝ) : b ∈ targetCoeffs ↔ b.1 = 2 := by
  rw [targetCoeffs_eq_fiber]
  exact withinDesign_eq_iff b (2, 0)

private def contrast (u v : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  u • LinearMap.fst ℝ ℝ ℝ + v • LinearMap.snd ℝ ℝ ℝ

private theorem contrast_apply (u v : ℝ) (b : ℝ × ℝ) :
    contrast u v b = u * b.1 + v * b.2 := rfl

private theorem mem_ker_withinDesign (b : ℝ × ℝ) :
    b ∈ withinDesign.ker ↔ b.1 = 0 := by
  simpa only [LinearMap.mem_ker, map_zero, Prod.fst_zero] using withinDesign_eq_iff b 0

/-- A contrast of the target coefficients is point identified exactly when its second weight is
zero. -/
example (u v : ℝ) :
    IsPointIdentified targetCoeffs withinDesign (contrast u v) withinFit ↔ v = 0 := by
  have hfiber : targetCoeffs ∩ withinDesign ⁻¹' {withinFit} =
      Set.univ ∩ withinDesign ⁻¹' {withinFit} := by
    rw [targetCoeffs_eq_fiber, Set.inter_self, Set.univ_inter]
  have hsame : IsPointIdentified targetCoeffs withinDesign (contrast u v) withinFit ↔
      IsPointIdentified Set.univ withinDesign (contrast u v) withinFit := by
    unfold IsPointIdentified identifiedSet
    rw [hfiber]
  have hp : ∃ b, withinDesign b = withinFit := ⟨(2, 0), rfl⟩
  rw [hsame, isPointIdentified_linear_iff _ _ _ hp]
  constructor
  · intro h
    have hd : ((0, 1) : ℝ × ℝ) ∈ withinDesign.ker := (mem_ker_withinDesign _).2 rfl
    simpa [contrast_apply] using LinearMap.mem_ker.mp (h hd)
  · intro h b hb
    rw [LinearMap.mem_ker, contrast_apply, (mem_ker_withinDesign b).1 hb, h, mul_zero,
      zero_mul, add_zero]

end

end MathEconLib.Examples.Econometrics.PanelContrast
