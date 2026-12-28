/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Probability.FinDist.SquaredTransport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Squared transport regression checks -/

set_option linter.privateModule false

open MathEconLib.Probability Finset

noncomputable section

private def p : FinDist (Fin 2) := FinDist.uniform

private def x (i : Fin 2) : ℝ := if i = 0 then 0 else 2
private def y (i : Fin 2) : ℝ := if i = 0 then 1 else 3
private def v (i : Fin 2) : ℝ := if i = 0 then 3 else 1

private theorem marginal (f : ℝ → ℝ) :
    p.expect (fun i ↦ f (y i)) = p.expect (fun i ↦ f (v i)) := by
  simp only [p, FinDist.expect, FinDist.uniform_pmf, smul_eq_mul, Fin.sum_univ_two]
  norm_num [y, v, add_comm]

private theorem comonotone : ∀ i j, 0 < p i → 0 < p j → x i < x j → y i ≤ y j := by
  intro i j _ _ h
  fin_cases i <;> fin_cases j <;> norm_num [x] at h <;> norm_num [y]

/-- Applying the named theorem to the equal-mass straight and crossed plans. -/
example : p.expect (fun i ↦ (x i - y i)^2) ≤
    p.expect (fun i ↦ (x i - v i)^2) :=
  FinDist.squaredCost_le p p x y x v comonotone (fun _ ↦ rfl) marginal

/-- The two plans have the same payoff marginals, but costs one and five. -/
example : p.expect (fun i ↦ (x i - y i)^2) = 1 ∧
    p.expect (fun i ↦ (x i - v i)^2) = 5 := by
  norm_num [p, FinDist.expect, FinDist.uniform_pmf, smul_eq_mul, Fin.sum_univ_two, x, y, v]
