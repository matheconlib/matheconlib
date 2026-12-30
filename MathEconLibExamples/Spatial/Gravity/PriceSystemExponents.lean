/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib

/-!
# Exponents of the gravity price system with isoelastic supply

Demand has elasticity `ϕ`, and output at location `i` is `c i * (p i / P i) ^ ψ`, where `p` are
producer prices, `P` are price indices, and `ψ` is the supply elasticity. Trade is balanced. With
`s = 1 + ϕ + ψ ≠ 0`, the income and price index equations are

`p i ^ s * P i ^ (-ψ) = ∑ j, K i j * c j / c i * (p j ^ (1 + ψ) * P j ^ (ϕ - ψ))` and
`P j ^ (-ϕ) = ∑ i, K i j * p i ^ (-ϕ)`.

Take the two left sides as the unknowns. Then every right side is a positive weighted sum of
products of their powers. This file checks the exponents. For `ϕ > 0` and `ψ ≥ 0`, the weights
`1 + ϕ` and `ϕ` show that the exponents do not enlarge a gap. For every positive kernel, the
transformed system then has exactly one anchored solution, with a free positive multiplier in front
of each right side.

The file does not show that both multipliers are one, and it does not recover prices or a gravity
equilibrium.

## Main statements

* `income_term_eq` and `price_index_term_eq`: The exponents turn the right sides into the unknowns.
* `sum_abs_priceSystemExponents_mul`: The weights leave the exponents without effect.
* `existsUnique_priceSystem`: Exactly one anchored solution of the transformed system.
-/

@[expose] public noncomputable section

open MathEconLib.BirkhoffHopf

namespace MathEconLib.Examples.Spatial.Gravity

/-- Exponents of the gravity price system with isoelastic supply. With `s = 1 + ϕ + ψ`, the unknowns
are `p ^ s * P ^ (-ψ)` and `P ^ (-ϕ)`. -/
def priceSystemExponents (ϕ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + ψ) / (1 + ϕ + ψ), -(1 + ϕ) / (1 + ϕ + ψ); -ϕ / (1 + ϕ + ψ), ψ / (1 + ϕ + ψ)]

/-- The exponents turn the right side of the income equation into the two unknowns. -/
theorem income_term_eq {p P ϕ ψ : ℝ} (hp : 0 < p) (hP : 0 < P) (hs : 1 + ϕ + ψ ≠ 0) :
    p ^ (1 + ψ) * P ^ (ϕ - ψ) =
      (p ^ (1 + ϕ + ψ) * P ^ (-ψ)) ^ priceSystemExponents ϕ ψ 0 0 *
        (P ^ (-ϕ)) ^ priceSystemExponents ϕ ψ 0 1 := by
  simp only [priceSystemExponents, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hp _).le (Real.rpow_pos_of_pos hP _).le,
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le, mul_assoc,
    ← Real.rpow_add hP]
  congr 2 <;> field_simp
  ring

/-- The exponents turn the right side of the price index equation into the two unknowns. -/
theorem price_index_term_eq {p P ϕ ψ : ℝ} (hp : 0 < p) (hP : 0 < P) (hs : 1 + ϕ + ψ ≠ 0) :
    p ^ (-ϕ) = (p ^ (1 + ϕ + ψ) * P ^ (-ψ)) ^ priceSystemExponents ϕ ψ 1 0 *
        (P ^ (-ϕ)) ^ priceSystemExponents ϕ ψ 1 1 := by
  simp only [priceSystemExponents, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hp _).le (Real.rpow_pos_of_pos hP _).le,
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hP.le, ← Real.rpow_mul hP.le, mul_assoc,
    ← Real.rpow_add hP]
  have e₁ : (1 + ϕ + ψ) * (-ϕ / (1 + ϕ + ψ)) = -ϕ := by field_simp
  have e₂ : -ψ * (-ϕ / (1 + ϕ + ψ)) + -ϕ * (ψ / (1 + ϕ + ψ)) = 0 := by ring
  rw [e₁, e₂, Real.rpow_zero, mul_one]

/-- For `ϕ > 0` and `ψ ≥ 0`, weights `1 + ϕ` and `ϕ` leave the exponents without effect. The rate is
then the coefficient of the kernel, at any trade costs. -/
theorem sum_abs_priceSystemExponents_mul {ϕ ψ : ℝ} (hϕ : 0 < ϕ) (hψ : 0 ≤ ψ) (k : Fin 2) :
    ∑ l, |priceSystemExponents ϕ ψ k l| * ![1 + ϕ, ϕ] l = ![1 + ϕ, ϕ] k := by
  have hs : 0 < 1 + ϕ + ψ := by linarith
  fin_cases k <;>
  · simp only [priceSystemExponents, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      abs_div, abs_neg, abs_of_pos hs, abs_of_pos hϕ, abs_of_nonneg hψ,
      abs_of_pos (show (0 : ℝ) < 1 + ϕ by linarith), abs_of_pos (show (0 : ℝ) < 1 + ψ by linarith)]
    first | (field_simp; ring) | field_simp

/-- For `ϕ > 0` and `ψ ≥ 0`, the system with these exponents and a free constant in each equation
has exactly one solution whose logs are zero at the location `o`. The unknowns are the logs of
`p ^ s * P ^ (-ψ)` and `P ^ (-ϕ)`, not of prices. The kernels of the two equations can differ, as
long as `q ^ 2` bounds the cross ratios of both. In a gravity model they are the trade kernel with
its rows and columns rescaled, and its transpose, which have the same cross ratios. -/
theorem existsUnique_priceSystem {S : Type*} [Fintype S] (o : S)
    {A : Fin 2 → Matrix S S ℝ} (hA : ∀ k i j, 0 < A k i j) {q : ℝ} (hq : 1 ≤ q)
    (hr : ∀ k, CrossRatioBound (A k) q) {ϕ ψ : ℝ} (hϕ : 0 < ϕ) (hψ : 0 ≤ ψ) :
    ∃! z : Fin 2 → S → ℝ, ∀ k, z k o = 0 ∧ ∀ i,
      logMulVecSystem A (priceSystemExponents ϕ ψ) z k i =
        z k i + logMulVecSystem A (priceSystemExponents ϕ ψ) z k o := by
  refine existsUnique_logMulVecSystem o hA (q := fun _ ↦ q) (fun _ ↦ hq) hr (w := ![1 + ϕ, ϕ])
    (θ := (q - 1) / (q + 1)) (fun k ↦ ?_) (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith) fun k ↦ ?_
  · fin_cases k
    · simpa using (by linarith : 0 < 1 + ϕ)
    · simpa using hϕ
  · rw [sum_abs_priceSystemExponents_mul hϕ hψ]

end MathEconLib.Examples.Spatial.Gravity
