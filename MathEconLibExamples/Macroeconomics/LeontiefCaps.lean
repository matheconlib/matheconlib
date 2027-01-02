/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings

/-!
# Resource caps and their prices

The same multiplier that maps demand to embodied resource use pulls
capacity rents and environmental charges back to final goods.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  {B : Matrix R I ℝ} {d u : I → ℝ} {c : R → ℝ}

/-- Free disposal cannot enlarge the demand region beyond these two
families of inequalities. Both minima are attained by the same plan. -/
theorem capped_iff (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    (∃ x : I → ℝ, 0 ≤ x ∧ d ≤ (1 - A) *ᵥ x ∧ x ≤ u ∧ B *ᵥ x ≤ c) ↔
      (1 - A)⁻¹ *ᵥ d ≤ u ∧ (B * (1 - A)⁻¹) *ᵥ d ≤ c := by
  have hu := (inverse_iff ha).mp hp
  have he : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ d) = d := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu.1), one_mulVec]
  constructor
  · rintro ⟨x, hx, h, hx', hc⟩
    exact ⟨(compare_plans ha hp (he.le.trans h)).trans hx',
      ((resource_minimum ha hp B hb hd).2 ⟨x, hx, h, rfl⟩).trans hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨_, requirements_nonneg hu.2 hd, he.ge, h, by rwa [mulVec_mulVec]⟩

/-- Split embodied requirements into direct production for final demand
and production throughout the upstream network. -/
theorem embodied_split (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (B : Matrix R I ℝ) (d : I → ℝ) :
    (B * (1 - A)⁻¹) *ᵥ d = B *ᵥ d + B *ᵥ (A *ᵥ ((1 - A)⁻¹ *ᵥ d)) := by
  rw [← mulVec_mulVec, ← mulVec_add, add_comm]
  exact congrArg (fun x ↦ B *ᵥ x) ((output_iff ha hp _ d).mpr rfl)

variable [Fintype R]

/-- Sector charges s and resource taxes t induce a unique price vector. -/
theorem charge_iff (hu : IsUnit (1 - A)) (B : Matrix R I ℝ)
    (s p : I → ℝ) (t : R → ℝ) :
    p = p ᵥ* A + (s + t ᵥ* B) ↔ p = (s + t ᵥ* B) ᵥ* (1 - A)⁻¹ := by
  have h := (isUnit_iff_isUnit_det _).mp hu
  have he : p ᵥ* (1 - A) = p - p ᵥ* A := by rw [vecMul_sub, vecMul_one]
  rw [← sub_eq_iff_eq_add', ← he]
  constructor
  · intro h₁
    rw [← h₁, vecMul_vecMul, mul_nonsing_inv _ h, vecMul_one]
  · intro h₁
    rw [h₁, vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]

/-- The price of final demand is exactly the bill for its gross output
and embodied resources. -/
theorem charge_bill (A : Matrix I I ℝ) (B : Matrix R I ℝ)
    (s d : I → ℝ) (t : R → ℝ) :
    ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d =
      s ⬝ᵥ ((1 - A)⁻¹ *ᵥ d) + t ⬝ᵥ ((B * (1 - A)⁻¹) *ᵥ d) := by
  rw [← dotProduct_mulVec, add_dotProduct, ← dotProduct_mulVec, mulVec_mulVec]

/-- Any nonnegative rents support a feasible demand that exhausts
their priced capacity. -/
theorem scarcity_support {s : I → ℝ} {t : R → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : (1 - A)⁻¹ *ᵥ d ≤ u) (hc : (B * (1 - A)⁻¹) *ᵥ d ≤ c)
    {e : I → ℝ} (he : s ⬝ᵥ ((1 - A)⁻¹ *ᵥ e) + t ⬝ᵥ ((B * (1 - A)⁻¹) *ᵥ e) =
      s ⬝ᵥ u + t ⬝ᵥ c) :
    ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ d ≤ ((s + t ᵥ* B) ᵥ* (1 - A)⁻¹) ⬝ᵥ e := by
  rw [charge_bill, charge_bill, he]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hs i))
    (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hc r) (ht r))

end MathEconLibExamples.Leontief
