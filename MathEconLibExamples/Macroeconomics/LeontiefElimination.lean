/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
public import Mathlib.Data.Matrix.Block

/-!
# Eliminating intermediate industries

The retained demand must include the inputs used to meet final demand in
the omitted sectors. The balance equivalence also works for signed plans.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J I ℝ} {D : Matrix J J ℝ}

/-- Recover the omitted plan and replace both technology and demand. -/
theorem eliminate_balance (hd : ∀ i j, 0 ≤ D i j) (hp : Productive D)
    (x d : I → ℝ) (y e : J → ℝ) :
    (x = A *ᵥ x + B *ᵥ y + d ∧ y = C *ᵥ x + D *ᵥ y + e) ↔
      x = (A + B * (1 - D)⁻¹ * C) *ᵥ x + (d + B *ᵥ ((1 - D)⁻¹ *ᵥ e)) ∧
      y = (1 - D)⁻¹ *ᵥ (C *ᵥ x + e) := by
  rw [add_comm (C *ᵥ x), add_assoc (D *ᵥ y), output_iff hd hp]
  apply and_congr_left
  intro hy
  rw [hy, mulVec_add, mulVec_add, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [add_comm, add_left_comm]

/-- The full system is productive exactly when the eliminated block and
the effective retained technology are both productive. -/
theorem eliminate_productive (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j) :
    Productive (fromBlocks A B C D) ↔
      Productive D ∧ Productive (A + B * (1 - D)⁻¹ * C) := by
  have hn : ∀ i j, 0 ≤ fromBlocks A B C D i j := by
    rintro (i|i) (j|j)
    exacts [ha i j, hb i j, hc i j, hd i j]
  have hs (hp : Productive D) : ∀ i j, 0 ≤ (A + B * (1 - D)⁻¹ * C) i j := by
    have hl := ((inverse_iff hd).mp hp).2
    exact fun i j ↦ add_nonneg (ha i j) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hb i l) (hl l k)) (hc k j))
  constructor
  · intro h
    have hp : Productive D := by
      obtain ⟨w, hw, hw'⟩ := h
      rw [fromBlocks_mulVec] at hw'
      refine ⟨w ∘ Sum.inr, fun j ↦ hw (.inr j), fun j ↦ ?_⟩
      have h0 := requirements_nonneg hc
        (show 0 ≤ w ∘ Sum.inl from fun i ↦ (hw (.inl i)).le)
      exact lt_of_le_of_lt (le_add_of_nonneg_left (h0 j)) (hw' (.inr j))
    refine ⟨hp, (demand_iff (hs hp)).mpr ?_⟩
    intro d hd0
    obtain ⟨w, hw, he⟩ := (demand_iff hn).mp h (Sum.elim d 0)
      (by rintro (i|j); exact hd0 i; exact le_rfl)
    rw [fromBlocks_mulVec] at he
    have hbal := (eliminate_balance (A := A) (B := B) (C := C) hd hp
      (w ∘ Sum.inl) d (w ∘ Sum.inr) 0).mp
      ⟨funext fun i ↦ congrFun he (.inl i), funext fun j ↦ congrFun he (.inr j)⟩
    exact ⟨w ∘ Sum.inl, fun i ↦ hw (.inl i), by simpa using hbal.1⟩
  · rintro ⟨hp, ht⟩
    apply (demand_iff hn).mpr
    intro f hf
    let d := f ∘ Sum.inl
    let e := f ∘ Sum.inr
    have he : 0 ≤ e := fun j ↦ hf (.inr j)
    have hl := ((inverse_iff hd).mp hp).2
    obtain ⟨x, hx, heq⟩ := (demand_iff (hs hp)).mp ht (d + B *ᵥ ((1 - D)⁻¹ *ᵥ e))
      (add_nonneg (show 0 ≤ d from fun i ↦ hf (.inl i))
        (requirements_nonneg hb (requirements_nonneg hl he)))
    let y := (1 - D)⁻¹ *ᵥ (C *ᵥ x + e)
    have hy : 0 ≤ y := requirements_nonneg hl (add_nonneg (requirements_nonneg hc hx) he)
    have hbal := (eliminate_balance (A := A) (B := B) (C := C) hd hp x d y e).mpr ⟨heq, rfl⟩
    refine ⟨Sum.elim x y, by rintro (i|j); exact hx i; exact hy j, ?_⟩
    rw [fromBlocks_mulVec]
    funext k
    cases k with
    | inl i => exact congrFun hbal.1 i
    | inr j => exact congrFun hbal.2 j

end MathEconLibExamples.Leontief
