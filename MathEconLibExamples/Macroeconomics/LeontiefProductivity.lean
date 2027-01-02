/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Productivity and the Leontief inverse

A i j is input i per unit of gross output j. A strictly positive surplus
at one scale is equivalent to meeting every nonnegative final demand.
The maximum ratio argument also compares any two production plans.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I : Type*} [Fintype I] {A : Matrix I I ℝ}

/-- A single gross output vector leaves a surplus in every sector. -/
def Productive (A : Matrix I I ℝ) : Prop :=
  ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (A *ᵥ w) i < w i

theorem inputs_mono (ha : ∀ i j, 0 ≤ A i j) {x y : I → ℝ} (h : x ≤ y) :
    A *ᵥ x ≤ A *ᵥ y :=
  fun i ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (ha i j)

/-- No positive component can be sustained by intermediate requirements alone. -/
theorem no_growth (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    {x : I → ℝ} (h : x ≤ A *ᵥ x) : x ≤ 0 := by
  obtain ⟨w, hw, hs⟩ := hp
  intro i
  change x i ≤ 0
  by_contra! hi
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j ↦ x j / w j)
    ⟨i, Finset.mem_univ _⟩
  let r := x k / w k
  have hr : 0 < r := (div_pos hi (hw i)).trans_le (hk i (Finset.mem_univ _))
  have he : x ≤ r • w := fun j ↦ (div_le_iff₀ (hw j)).mp (hk j (Finset.mem_univ _))
  have hu := (h k).trans (inputs_mono ha he k)
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at hu
  have hl := hu.trans_lt (mul_lt_mul_of_pos_left (hs k) hr)
  simp [r, div_mul_cancel₀ _ (hw k).ne'] at hl

/-- A common weighted contraction factor always exists. -/
theorem weighted_iff (ha : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ ∃ (w : I → ℝ) (q : ℝ), (∀ i, 0 < w i) ∧ 0 ≤ q ∧ q < 1 ∧
      A *ᵥ w ≤ q • w := by
  constructor
  · rintro ⟨w, hw, hs⟩
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨w, 0, hw, le_rfl, zero_lt_one, fun i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
        (fun j ↦ (A *ᵥ w) j / w j) Finset.univ_nonempty
      have hn : 0 ≤ A *ᵥ w := by
        simpa using inputs_mono ha (show (0 : I → ℝ) ≤ w from fun i ↦ (hw i).le)
      exact ⟨w, (A *ᵥ w) k / w k, hw, div_nonneg (hn k) (hw k).le,
        (div_lt_one (hw k)).mpr (hs k),
        fun i ↦ (div_le_iff₀ (hw i)).mp (hk i (Finset.mem_univ _))⟩
  · rintro ⟨w, q, hw, _, hq, h⟩
    exact ⟨w, hw, fun i ↦ (h i).trans_lt (mul_lt_of_lt_one_left (hw i) hq)⟩

variable [DecidableEq I]

/-- Greater net deliveries require weakly greater gross output in every sector. -/
theorem compare_plans (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A) {x y : I → ℝ}
    (h : (1 - A) *ᵥ x ≤ (1 - A) *ᵥ y) : x ≤ y := by
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at h
  apply sub_nonpos.mp
  apply no_growth ha hp
  rw [mulVec_sub]
  intro i
  have hi := h i
  simp only [Pi.sub_apply] at hi ⊢
  linarith

/-- Include invertibility explicitly since matrix inverse is total in Lean. -/
theorem inverse_iff (ha : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j := by
  constructor
  · intro hp
    have hu : IsUnit (1 - A) := mulVec_injective_iff_isUnit.mp fun x y h ↦
      le_antisymm (compare_plans ha hp h.le) (compare_plans ha hp h.ge)
    refine ⟨hu, fun i j ↦ ?_⟩
    have hn : (0 : I → ℝ) ≤ (1 - A)⁻¹ *ᵥ Pi.single j 1 := by
      apply compare_plans ha hp
      rw [mulVec_zero, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
        one_mulVec]
      intro k
      simp [Pi.single_apply]
      split <;> simp
    rw [mulVec_single_one] at hn
    exact hn i
  · rintro ⟨hu, hi⟩
    let x := (1 - A)⁻¹ *ᵥ (1 : I → ℝ)
    have hx : (1 - A) *ᵥ x = 1 := by
      unfold x
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
    have hn : 0 ≤ x := by
      simpa [x] using inputs_mono hi (show (0 : I → ℝ) ≤ 1 from fun _ ↦ zero_le_one)
    have hb : 0 ≤ A *ᵥ x := by simpa using inputs_mono ha hn
    rw [sub_mulVec, one_mulVec] at hx
    have hs (i) : (A *ᵥ x) i < x i := sub_pos.mp (show 0 < (x - A *ᵥ x) i by
      rw [hx]; exact zero_lt_one)
    exact ⟨x, fun i ↦ (hb i).trans_lt (hs i), hs⟩

/-- The inverse gives the unique solution, including among signed plans. -/
theorem output_iff (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A) (x d : I → ℝ) :
    x = A *ᵥ x + d ↔ x = (1 - A)⁻¹ *ᵥ d := by
  have hu := (inverse_iff ha).mp hp |>.1
  have he : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ d) = d := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  constructor
  · intro h
    apply mulVec_injective_iff_isUnit.mpr hu
    rw [he, sub_mulVec, one_mulVec, sub_eq_iff_eq_add']
    exact h
  · intro h
    have hx : (1 - A) *ᵥ x = d := by rw [h, he]
    rwa [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at hx

omit [DecidableEq I] in
/-- Meeting every nonnegative final demand is equivalent to productivity. -/
theorem demand_iff (ha : ∀ i j, 0 ≤ A i j) :
    Productive A ↔ ∀ d : I → ℝ, 0 ≤ d → ∃ x : I → ℝ, 0 ≤ x ∧ x = A *ᵥ x + d := by
  classical
  constructor
  · intro hp d hd
    refine ⟨(1 - A)⁻¹ *ᵥ d, ?_, (output_iff ha hp _ d).mpr rfl⟩
    simpa using inputs_mono ((inverse_iff ha).mp hp).2 hd
  · intro h
    obtain ⟨x, hx, he⟩ := h 1 (fun _ ↦ zero_le_one)
    have hn : 0 ≤ A *ᵥ x := by simpa using inputs_mono ha hx
    have hs (i) : (A *ᵥ x) i < x i := by
      have hi := congrFun he i
      simp only [Pi.add_apply, Pi.one_apply] at hi
      linarith
    exact ⟨x, fun i ↦ (hn i).trans_lt (hs i), hs⟩

/-- The inverse prices the gross requirements of an arbitrary nonnegative
final demand. Any plan covering that demand uses at least as much of every
external resource with nonnegative unit requirements. -/
theorem resource_minimum {R : Type*} (ha : ∀ i j, 0 ≤ A i j) (hp : Productive A)
    (B : Matrix R I ℝ) (hb : ∀ r i, 0 ≤ B r i) {d : I → ℝ} (hd : 0 ≤ d) :
    IsLeast {u | ∃ x : I → ℝ, 0 ≤ x ∧ d ≤ (1 - A) *ᵥ x ∧ u = B *ᵥ x}
      ((B * (1 - A)⁻¹) *ᵥ d) := by
  have hu := (inverse_iff ha).mp hp
  have he : (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ d) = d := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu.1), one_mulVec]
  rw [← mulVec_mulVec]
  constructor
  · exact ⟨_, by simpa using inputs_mono hu.2 hd, he.ge, rfl⟩
  · rintro _ ⟨x, _, hx, rfl⟩ r
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (compare_plans ha hp (he.le.trans hx) i) (hb r i)

end MathEconLibExamples.Leontief
