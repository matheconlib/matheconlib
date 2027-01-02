/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Conditional least squares through the public import

The worked regression distinguishes the weighted mean from the unweighted one.
One group consists entirely of a null row and another group has no rows.
-/

namespace MathEconLibTest.Statistics.ConditionalLeastSquares

open MathEconLib.Probability MathEconLib.Statistics.LinearRegression
open scoped InnerProductSpace

section Signatures

variable {Ω G : Type*} [Fintype Ω] (d : FinDist Ω) (g : Ω → G) (y z : Ω → ℝ) (m n : G → ℝ)

noncomputable example : (Ω → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω := weightedRows d

example (i : Ω) : weightedRows d y i = Real.sqrt (d.pmf i) * y i :=
  weightedRows_apply d y i

noncomputable example : (G → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω := weightedGroupDesign d g

example (i : Ω) : weightedGroupDesign d g m i = Real.sqrt (d.pmf i) * m (g i) :=
  weightedGroupDesign_apply d g m i

example : ⟪weightedRows d y, weightedRows d z⟫_ℝ = d.expect (fun i ↦ y i * z i) :=
  inner_weightedRows d y z

example : ‖weightedRows d y - weightedGroupDesign d g m‖ ^ 2 =
    d.expect (fun i ↦ (y i - m (g i)) ^ 2) :=
  norm_sub_weightedGroupDesign_sq d g y m

example : weightedGroupDesign d g m = weightedGroupDesign d g n ↔
    ∀ i, 0 < d.pmf i → m (g i) = n (g i) :=
  weightedGroupDesign_eq_iff d g m n

variable [DecidableEq G]

example : IsLeastSquaresCoeff (weightedGroupDesign d g) (weightedRows d y) m ↔
    d.IsFiberMean g y m :=
  isLeastSquaresCoeff_weightedGroupDesign_iff d g y m

example (hm : d.IsFiberMean g y m) :
    residualMaker (weightedGroupDesign d g) (weightedRows d y) =
      weightedRows d (fun i ↦ y i - m (g i)) :=
  residualMaker_weightedGroupDesign d g hm

end Signatures

-- The two positive rows have outcomes 0 and 4 with respective weights 1/4 and 3/4.
-- Group 1 contains only the null row with outcome 99. Groups 2 and above are empty.
-- The entire solution set is given by one equation, and the minimum loss is 3.
example (m : ℕ → ℝ) :
    let d : FinDist (Fin 3) :=
      FinDist.mixture ⟨1 / 4, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)
    let g : Fin 3 → ℕ := fun i ↦ if i = 2 then 1 else 0
    let y : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 4 else 99
    (IsLeastSquaresCoeff (weightedGroupDesign d g) (weightedRows d y) m ↔ m 0 = 3) ∧
      ‖weightedRows d y - weightedGroupDesign d g m‖ ^ 2 = 3 + (m 0 - 3) ^ 2 := by
  intro d g y
  rw [isLeastSquaresCoeff_weightedGroupDesign_iff, FinDist.isFiberMean_iff,
    norm_sub_weightedGroupDesign_sq]
  constructor
  · constructor
    · intro h
      have h1 := h (fun _ ↦ 1)
      norm_num [d, g, y, FinDist.expect_eq_sum, Fin.sum_univ_three, -FinDist.pmf_eq_coe,
        FinDist.mixture_pmf, FinDist.pure_pmf, smul_eq_mul] at h1
      linarith
    · intro h b
      norm_num [d, g, y, FinDist.expect_eq_sum, Fin.sum_univ_three, -FinDist.pmf_eq_coe,
        FinDist.mixture_pmf, FinDist.pure_pmf, smul_eq_mul, h]
      ring
  · norm_num [d, g, y, FinDist.expect_eq_sum, Fin.sum_univ_three, -FinDist.pmf_eq_coe,
      FinDist.mixture_pmf, FinDist.pure_pmf, smul_eq_mul]
    ring

end MathEconLibTest.Statistics.ConditionalLeastSquares
