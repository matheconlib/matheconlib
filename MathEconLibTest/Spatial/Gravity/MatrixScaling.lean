/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLibExamples.Spatial.Gravity.MatrixScaling

/-!
# Matrix scaling in two concrete economies

Two origins and three destinations check the order of rows and columns. Two cities check the factors
themselves against numbers worked out by hand.
-/

-- This module only contains `example`s and private declarations.
set_option linter.privateModule false

open MathEconLib.Examples.Spatial.Gravity

namespace MathEconLibTest.Spatial.Gravity.MatrixScaling

/-- Two origins and three destinations, with different kernel entries, incomes, and expenditures. -/
example : let K : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 3; 2, 1, 1]
    ∃! x : (Fin 2 → ℝ) × (Fin 3 → ℝ), (∀ i, 0 < x.1 i) ∧ (∀ j, 0 < x.2 j) ∧ x.1 0 = 1 ∧
      (∀ i, ∑ j, x.1 i * K i j * x.2 j = ![4, 5] i) ∧
        ∀ j, ∑ i, x.1 i * K i j * x.2 j = ![2, 3, 4] j := by
  intro K
  refine existsUnique_scaling 0 (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [K]
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_succ]

/-- The kernel is one at home and one half between the two cities. -/
private noncomputable def twoCities : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

/-- With incomes and expenditures two and five, any normalized factors are one and two on both
sides. Each city then sells one to the other, and the two cities sell one and four at home. -/
example (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (h0 : a 0 = 1)
    (row : ∀ i, ∑ j, a i * twoCities i j * b j = ![2, 5] i)
    (col : ∀ j, ∑ i, a i * twoCities i j * b j = ![2, 5] j) :
    (Matrix.of fun i j ↦ a i * twoCities i j * b j) = !![1, 1; 1, 4] := by
  have h := (existsUnique_scaling (K := twoCities) (Y := ![2, 5]) (E := ![2, 5]) 0
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoCities])
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num) rfl).unique
    (y₁ := (a, b)) (y₂ := (![1, 2], ![1, 2])) ⟨ha, hb, h0, row, col⟩
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun j ↦ by fin_cases j <;> norm_num, rfl,
      fun i ↦ by fin_cases i <;> norm_num [twoCities, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> norm_num [twoCities, Fin.sum_univ_two]⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoCities]

end MathEconLibTest.Spatial.Gravity.MatrixScaling
