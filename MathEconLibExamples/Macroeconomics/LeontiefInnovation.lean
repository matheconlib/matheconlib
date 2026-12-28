/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefValuation
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing rank-one improvements using the original technology

A common process reduces an input bundle u in proportion to sector weights v.
The Sherman–Morrison formula values this change from the original inverse alone.
For a single coefficient, the feedback entry has its indices reversed.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  {u v : I → ℝ} {h : ℝ}

/-- Gross value of intensity h, with initial slope k and feedback f. -/
noncomputable def gain (k f h : ℝ) : ℝ := h * k / (1 + h * f)

omit [DecidableEq I] in
private theorem outer_apply (u v x : I → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

/-- Rank-one inverse change for a whole bundle of inputs and users. -/
theorem rank_one_inverse (ha : IsUnit (1 - A))
    (ht : IsUnit (1 - (A - h • vecMulVec u v)))
    (hf : 1 + h * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ u)) ≠ 0) :
    (1 - A)⁻¹ - (1 - (A - h • vecMulVec u v))⁻¹ =
      (h / (1 + h * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ u)))) •
        vecMulVec ((1 - A)⁻¹ *ᵥ u) (v ᵥ* (1 - A)⁻¹) := by
  apply ext_of_mulVec_single
  intro i
  let d : I → ℝ := Pi.single i (1 : ℝ)
  let y := (1 - (A - h • vecMulVec u v))⁻¹ *ᵥ d
  have e := output_savings ha ht d
  rw [sub_sub_cancel, smul_mulVec, outer_apply, mulVec_smul, mulVec_smul, smul_smul] at e
  have eq := congrArg (fun x ↦ v ⬝ᵥ x) e
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at eq
  have scale : h * (v ⬝ᵥ y) =
      h / (1 + h * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ u))) * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ d)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hf]
    unfold y
    linarith [congrArg (h * ·) eq]
  rw [sub_mulVec, smul_mulVec, outer_apply, ← dotProduct_mulVec, smul_smul]
  exact e.trans (congrArg (fun t : ℝ ↦ t • ((1 - A)⁻¹ *ᵥ u)) scale)

variable [Fintype R]

/-- The old embodied resource bill of u times exposed old output gives
the numerator coefficient. Only one scalar feedback correction remains. -/
theorem rank_one_value (ha : IsUnit (1 - A))
    (ht : IsUnit (1 - (A - h • vecMulVec u v)))
    (hf : 1 + h * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ u)) ≠ 0)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    savingValue A (A - h • vecMulVec u v) B p d =
      gain ((p ⬝ᵥ (B *ᵥ ((1 - A)⁻¹ *ᵥ u))) * (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ d)))
        (v ⬝ᵥ ((1 - A)⁻¹ *ᵥ u)) h := by
  rw [← bill_change ha ht]
  change p ⬝ᵥ ((B * (1 - A)⁻¹) *ᵥ d) - p ⬝ᵥ ((B * (1 - (A - h • vecMulVec u v))⁻¹) *ᵥ d) = _
  rw [← dotProduct_sub, ← sub_mulVec, ← Matrix.mul_sub, rank_one_inverse ha ht hf,
    ← mulVec_mulVec, smul_mulVec, outer_apply, ← dotProduct_mulVec,
    mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  unfold gain
  ring

/-- Initial value per unit of the (i,j) coefficient cut. -/
noncomputable def exposure (A : Matrix I I ℝ) (B : Matrix R I ℝ)
    (p : R → ℝ) (d : I → ℝ) (i j : I) : ℝ :=
  (p ⬝ᵥ (B *ᵥ ((1 - A)⁻¹).col i)) * ((1 - A)⁻¹ *ᵥ d) j

theorem exposure_nonneg (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    {B : Matrix R I ℝ} (hb : ∀ r k, 0 ≤ B r k) {p : R → ℝ} {d : I → ℝ}
    (hpr : 0 ≤ p) (hd : 0 ≤ d) (i j : I) : 0 ≤ exposure A B p d i j := by
  have hl := ((inverse_iff ha).mp hp).2
  have hc : 0 ≤ ((1 - A)⁻¹).col i := fun k ↦ hl k i
  exact mul_nonneg (Finset.sum_nonneg fun r _ ↦
    mul_nonneg (hpr r) (requirements_nonneg hb hc r)) (requirements_nonneg hl hd j)

/-- Value a feasible single coefficient cut without inverting the replacement. -/
theorem single_value (ha : ∀ k l, 0 ≤ A k l) (hp : Productive A)
    {i j : I} (hh : 0 ≤ h) (hc : h ≤ A i j)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    savingValue A (A - single i j h) B p d =
      gain (exposure A B p d i j) ((1 - A)⁻¹ j i) h := by
  have he : h • vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j 1) = single i j h := by
    ext k l
    by_cases e : i = k <;> by_cases f : j = l <;>
      simp [vecMulVec_apply, e, f, eq_comm]
  have ht : ∀ k l, 0 ≤ (A - single i j h) k l := by
    intro k l
    rw [Matrix.sub_apply, single_apply]
    split
    · next e => obtain ⟨rfl, rfl⟩ := e; exact sub_nonneg.mpr hc
    · simpa using ha k l
  have hl : ∀ k l, (A - single i j h) k l ≤ A k l := by
    intro k l
    rw [Matrix.sub_apply, single_apply]
    exact sub_le_self _ (by split <;> first | assumption | exact le_rfl)
  have hu := (inverse_iff ha).mp hp
  have hv := ((inverse_iff ht).mp (productive_of_reduction hp hl)).1
  rw [← he] at hv ⊢
  have hf : 0 < 1 + h * (1 - A)⁻¹ j i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hh (hu.2 j i))
  rw [rank_one_value hu.1 hv]
  · simp only [exposure, single_one_dotProduct, mulVec_single_one, col_apply]
  · simpa only [single_one_dotProduct, mulVec_single_one, col_apply] using hf.ne'

end MathEconLibExamples.Leontief
