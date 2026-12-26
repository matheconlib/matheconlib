/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pricing groundwater depletion

Farm benefits are net of private pumping costs. The district prices aggregate drawdown
damage in a single period. Fee revenue is a transfer in the Pigou welfare objective.
-/

@[expose] public noncomputable section

namespace MathEconLib.GroundwaterPumping

open MathEconLib.Competition

variable {I : Type*}

/-- Quadratic private returns and common damage from total extraction. -/
def aquifer (a b : I → ℝ) (k : ℝ) : Pigou.Problem I where
  benefit i x := a i * x - b i * x ^ 2
  damage q := k * q ^ 2

/-- A well can be idle when its first unit earns less than the fee. -/
theorem private_response {a b x fee : ℝ} (hb : 0 ≤ b)
    (h : a - 2 * b * x = fee ∨ (x = 0 ∧ a ≤ fee)) {y : ℝ} (hy : 0 ≤ y) :
    a * y - b * y ^ 2 - fee * y ≤ a * x - b * x ^ 2 - fee * x := by
  rcases h with h | ⟨rfl, ha⟩
  · rw [← h]
    linarith only [mul_nonneg hb (sq_nonneg (y - x))]
  · linarith only [mul_nonneg hb (sq_nonneg y), mul_le_mul_of_nonneg_right ha hy]

/-- The marginal damage fee decentralizes a welfare maximum, including corner solutions. -/
theorem efficient_pumping [Fintype I] {a b x : I → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, a i - 2 * b i * x i = 2 * k * (∑ j, x j) ∨
      (x i = 0 ∧ a i ≤ 2 * k * (∑ j, x j))) :
    x ∈ (aquifer a b k).welfareMaximizers := by
  apply Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse (τ := 2 * k * (∑ j, x j))
  · rw [Pigou.Problem.isTaxResponse_iff]
    intro i
    refine ⟨hx i, ?_⟩
    intro y hy
    exact private_response (hb i) (h i) hy
  · rw [Pigou.Problem.supportsDamageAt_iff]
    intro t _
    change k * (∑ j, x j) ^ 2 + 2 * k * (∑ j, x j) * (t - ∑ j, x j) ≤ k * t ^ 2
    linarith only [mul_nonneg hk (sq_nonneg (t - ∑ j, x j))]

-- At a fee of five, one well pumps 2.5 and the other shuts down.
example : (fun i : Bool => if i then (5 : ℝ) / 2 else 0) ∈
    (aquifer (fun i : Bool => if i then 10 else 2) (fun _ => 1) 1).welfareMaximizers := by
  apply efficient_pumping
  · norm_num
  · intro i
    norm_num
  · intro i
    cases i <;> norm_num
  · intro i
    cases i <;> norm_num [Fintype.sum_bool]

end MathEconLib.GroundwaterPumping
