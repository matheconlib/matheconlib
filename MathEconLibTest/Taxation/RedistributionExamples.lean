/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the redistribution examples, imported through the examples umbrella. -/

public section

namespace MathEconLibTest.Taxation.RedistributionExamples

open Matrix MathEconLib.Taxation MathEconLibExamples.Taxation.Brackets
  MathEconLibExamples.Taxation.Redistribution

theorem threeBrackets_uniform_pin :
    2 * threeBrackets.tax ((1 / 2 + 7 / 2) / 2) ≤
      threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) :=
  threeBrackets_uniform

theorem sum_map_permMatrix_mulVec_pin {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (T : ℝ → ℝ) (x : n → ℝ) :
    ∑ i, T ((σ.permMatrix ℝ *ᵥ x) i) = ∑ i, T (x i) :=
  sum_map_permMatrix_mulVec σ T x

theorem mixing_mem_doublyStochastic_pin : mixing ∈ doublyStochastic ℝ (Fin 2) :=
  mixing_mem_doublyStochastic

theorem mixing_mulVec_pin : mixing *ᵥ ![0, 4] = ![1, 3] :=
  mixing_mulVec

theorem threeBrackets_mixing_le_pin {x : Fin 2 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, threeBrackets.tax ((mixing *ᵥ x) i) ≤ ∑ i, threeBrackets.tax (x i) :=
  threeBrackets_mixing_le hx

theorem threeBrackets_mixing_lt_pin :
    ∑ i, threeBrackets.tax ((mixing *ᵥ ![0, 4]) i) < ∑ i, threeBrackets.tax (![0, 4] i) :=
  threeBrackets_mixing_lt

theorem sum_sq_sub_sum_sq_mulVec_pin {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ doublyStochastic ℝ n) (x : n → ℝ) :
    ∑ j, x j ^ 2 - ∑ i, (A *ᵥ x) i ^ 2 = ∑ i, ∑ j, A i j * (x j - (A *ᵥ x) i) ^ 2 :=
  sum_sq_sub_sum_sq_mulVec hA x

theorem mixing_sum_sq_sub_pin :
    ∑ j, ![(0 : ℝ), 4] j ^ 2 - ∑ i, (mixing *ᵥ ![0, 4]) i ^ 2 = 6 :=
  mixing_sum_sq_sub

theorem collapse_row_sum_pin (i : Fin 2) : ∑ j, collapse i j = 1 :=
  collapse_row_sum i

theorem collapse_sum_sq_lt_pin :
    ∑ j, ![(1 : ℝ), 0] j ^ 2 < ∑ i, (collapse *ᵥ ![1, 0]) i ^ 2 :=
  collapse_sum_sq_lt

end MathEconLibTest.Taxation.RedistributionExamples
