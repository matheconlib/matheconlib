/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathEconLib.Probability.FinDist.Gini
public import MathEconLib.Probability.FinDist.LorenzOrder
public import MathEconLibExamples.Taxation.Brackets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Redistribution between two taxpayers

A doubly stochastic matrix redistributes incomes: each new income is a convex combination of the
old ones and the total is preserved. Under a convex tax the total tax cannot rise
(`ConvexOn.sum_map_mulVec_le`). Three cases:

* the uniform matrix gives equal sharing, `2 * T ((a + b) / 2) ≤ T a + T b`
  (`threeBrackets_uniform`);
* a permutation matrix only relabels the incomes and leaves the total tax unchanged
  (`sum_map_permMatrix_mulVec`);
* `mixing`, which keeps three quarters of each income and passes one quarter to the other
  taxpayer, sends `0, 4` to `1, 3`. Under `threeBrackets` the total tax falls from `4/5` to
  `2/5` (`threeBrackets_mixing_lt`), the same total as equal sharing at `2, 2`.
  With equal taxpayer weights, Lorenz dominance gives a weak decrease in Gini (`mixing_gini_le`),
  and the pairwise formula gives the decrease from `1/2` to `1/4` (`mixing_gini_values`).
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Taxation.Redistribution

open Set Matrix MathEconLib.Probability MathEconLib.Taxation MathEconLibExamples.Taxation.Brackets

/-- Equal sharing between two taxpayers, as the uniform-matrix case. -/
theorem threeBrackets_uniform :
    2 * threeBrackets.tax ((1 / 2 + 7 / 2) / 2) ≤
      threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) := by
  have h := (threeBrackets.convexOn_tax monotone_threeBrackets_rate).card_mul_map_sum_div_card_le
    (x := ![1 / 2, 7 / 2]) fun i ↦ by fin_cases i <;> norm_num
  simpa [Fin.sum_univ_two] using h

/-- A permutation matrix leaves the total of any function unchanged. -/
theorem sum_map_permMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n)
    (T : ℝ → ℝ) (x : n → ℝ) : ∑ i, T ((σ.permMatrix ℝ *ᵥ x) i) = ∑ i, T (x i) := by
  rw [permMatrix_mulVec]
  exact Equiv.sum_comp σ fun i ↦ T (x i)

/-- Keep three quarters of one's income and pass one quarter to the other taxpayer. -/
def mixing : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

theorem mixing_mem_doublyStochastic : mixing ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [mixing]
  · fin_cases i <;> norm_num [mixing, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [mixing, Fin.sum_univ_two]

theorem mixing_mulVec : mixing *ᵥ ![0, 4] = ![1, 3] := by
  ext i
  fin_cases i <;> norm_num [mixing, mulVec, dotProduct, Fin.sum_univ_two]

/-- The general comparison, applied to `threeBrackets` and `mixing`. -/
theorem threeBrackets_mixing_le {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, threeBrackets.tax ((mixing *ᵥ x) i) ≤ ∑ i, threeBrackets.tax (x i) :=
  (threeBrackets.convexOn_tax monotone_threeBrackets_rate).sum_map_mulVec_le
    mixing_mem_doublyStochastic hx

theorem threeBrackets_tax_one : threeBrackets.tax 1 = 0 := by
  rw [threeBrackets_tax]; norm_num [max_def]

/-- Incomes `0, 4` pay `4/5`; after mixing, `1, 3` pay `2/5`. -/
theorem threeBrackets_mixing_lt :
    ∑ i, threeBrackets.tax ((mixing *ᵥ ![0, 4]) i) < ∑ i, threeBrackets.tax (![0, 4] i) := by
  rw [mixing_mulVec]
  norm_num [Fin.sum_univ_two, threeBrackets_tax_one, threeBrackets_tax_three,
    threeBrackets_tax_four]

local notation "taxpayerLaw" => (FinDist.uniform (α := Fin 2))

/-- Mixing raises the Lorenz curve and hence weakly decreases Gini for the two incomes. -/
theorem mixing_gini_le :
    (taxpayerLaw).gini (mixing *ᵥ ![0, 4]) ≤ (taxpayerLaw).gini ![0, 4] := by
  have hnonneg : ∀ i : Fin 2, 0 ≤ (![0, 4] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hmixed i : 0 ≤ (mixing *ᵥ ![0, 4]) i :=
    mulVec_apply_mem_of_mem_doublyStochastic (convex_Ici (0 : ℝ))
      mixing_mem_doublyStochastic hnonneg i
  have hmean : (taxpayerLaw).expect ![0, 4] = (taxpayerLaw).expect (mixing *ᵥ ![0, 4]) := by
    simp only [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card]
    rw [sum_mulVec_of_mem_doublyStochastic mixing_mem_doublyStochastic]
  have hpos : 0 < (taxpayerLaw).expect (![0, 4] : Fin 2 → ℝ) := by
    norm_num [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  refine (taxpayerLaw).gini_le_of_lorenz_ge _ taxpayerLaw _ hmixed hnonneg ?_
  refine (FinDist.lorenz_le_iff_expect_convex_ge hpos hmean).2 ?_
  intro φ hφ
  have hsum := hφ.sum_map_mulVec_le (x := ![0, 4]) mixing_mem_doublyStochastic
    (fun _ ↦ mem_univ _)
  simpa only [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Function.comp_apply] using
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card (Fin 2)))

/-- With equal weights, mixing decreases the coefficient from `1 / 2` to `1 / 4`. -/
theorem mixing_gini_values :
    (taxpayerLaw).gini ![0, 4] = 1 / 2 ∧ (taxpayerLaw).gini (mixing *ᵥ ![0, 4]) = 1 / 4 := by
  rw [mixing_mulVec]
  constructor
  · have hmean : (taxpayerLaw).expect (![0, 4] : Fin 2 → ℝ) = 2 := by
      norm_num [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
    rw [(taxpayerLaw).gini_eq_sum_abs ![0, 4] (by rw [hmean]; norm_num), hmean]
    norm_num [FinDist.uniform_apply, Fin.sum_univ_two]
  · have hmean : (taxpayerLaw).expect (![1, 3] : Fin 2 → ℝ) = 2 := by
      norm_num [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
    rw [(taxpayerLaw).gini_eq_sum_abs ![1, 3] (by rw [hmean]; norm_num), hmean]
    norm_num [FinDist.uniform_apply, Fin.sum_univ_two]

end MathEconLibExamples.Taxation.Redistribution
