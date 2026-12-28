/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# When does a Leontief technology investment pay?

Compare two fixed technologies serving the same final demands. Resource
prices are supplied and common to both plans within each period. A fee
is paid once, in present-value units. No resale or capacity effects enter.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I]
  {A T : Matrix I I ℝ} {B : Matrix R I ℝ} {p : R → ℝ} {d : I → ℝ}

/-- Bill for the primary resources embodied in final demand. -/
noncomputable def bill (A : Matrix I I ℝ) (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) : ℝ :=
  ∑ r, p r * ((B * (1 - A)⁻¹) *ᵥ d) r

/-- Price the direct input reductions through the old supply network,
evaluating the affected activities at their new output levels. -/
noncomputable def savingValue (A T : Matrix I I ℝ) (B : Matrix R I ℝ)
    (p : R → ℝ) (d : I → ℝ) : ℝ :=
  ∑ r, p r * ((B * (1 - A)⁻¹) *ᵥ ((A - T) *ᵥ ((1 - T)⁻¹ *ᵥ d))) r

/-- The coefficient-based valuation equals the entire bill reduction. -/
theorem bill_change (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    bill A B p d - bill T B p d = savingValue A T B p d := by
  unfold savingValue
  rw [← resource_savings ha ht]
  simp only [bill, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem value_nonneg (ht : ∀ i j, 0 ≤ T i j) (h : ∀ i j, T i j ≤ A i j)
    (ha : Productive A) (hb : ∀ r i, 0 ≤ B r i) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    0 ≤ savingValue A T B p d := by
  have hu := (inverse_iff (A := A) (fun i j ↦ (ht i j).trans (h i j))).mp ha
  have hv := (inverse_iff ht).mp (productive_of_reduction ha h)
  rw [← bill_change hu.1 hv.1, sub_nonneg]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (resource_mono ht h ha hb hd r) (hp r)

private theorem positive_sum {K : Type*} [Fintype K] {a b : K → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    0 < ∑ k, a k * b k ↔ ∃ k, 0 < a k ∧ 0 < b k := by
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ ↦ mul_nonneg (ha k) (hb k))]
  simp [mul_pos_iff, not_lt_of_ge (ha _)]

/-- A strict saving requires an active improved use and a positive-priced
resource embodied in the input it displaces. Each of these is also observable
from the two technologies, demand and prices. -/
theorem value_pos_iff (ht : ∀ i j, 0 ≤ T i j) (h : ∀ i j, T i j ≤ A i j)
    (ha : Productive A) (hb : ∀ r i, 0 ≤ B r i) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    0 < savingValue A T B p d ↔
      ∃ r, 0 < p r ∧ ∃ i, 0 < (B * (1 - A)⁻¹) r i ∧
        ∃ j, T i j < A i j ∧ 0 < ((1 - T)⁻¹ *ᵥ d) j := by
  have hu := (inverse_iff (A := A) (fun i j ↦ (ht i j).trans (h i j))).mp ha
  have hv := (inverse_iff ht).mp (productive_of_reduction ha h)
  have hx := requirements_nonneg hv.2 hd
  have hg : ∀ i j, 0 ≤ (A - T) i j := fun i j ↦ sub_nonneg.mpr (h i j)
  have hy := requirements_nonneg hg hx
  have hm (r i) : 0 ≤ (B * (1 - A)⁻¹) r i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hb r k) (hu.2 k i)
  have hz := requirements_nonneg hm hy
  unfold savingValue
  rw [positive_sum (fun r ↦ hp r) (fun r ↦ hz r)]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  refine (positive_sum (hm r) (fun i ↦ hy i)).trans ?_
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  refine (positive_sum (hg i) (fun j ↦ hx j)).trans ?_
  simp only [Matrix.sub_apply, sub_pos]

/-- The exact break-even fee and strict investment rule. -/
theorem investment (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (F : ℝ) :
    (bill T B p d + F < bill A B p d ↔ F < savingValue A T B p d) ∧
    (bill T B p d + F = bill A B p d ↔ F = savingValue A T B p d) := by
  rw [← bill_change ha ht]
  constructor <;> constructor <;> intro h <;> linarith

/-- When the process also changes direct resource intensities from B to C,
charge their difference at the replacement output. This adjustment may be negative. -/
theorem joint_investment (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B C : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (F : ℝ) :
    bill T C p d + F < bill A B p d ↔
      F < savingValue A T B p d + ∑ r, p r * ((B - C) *ᵥ ((1 - T)⁻¹ *ᵥ d)) r := by
  rw [← bill_change ha ht]
  have he : (∑ r, p r * ((B - C) *ᵥ ((1 - T)⁻¹ *ᵥ d)) r) =
      bill T B p d - bill T C p d := by
    simp only [sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, bill]
  rw [he]
  constructor <;> intro h <;> linarith

/-- A fixed installation across a finite horizon, with varying demands,
resource prices and discount weights. The fee is incurred only once. -/
theorem horizon_iff {K : Type*} [Fintype K] (ha : IsUnit (1 - A)) (ht : IsUnit (1 - T))
    (B : Matrix R I ℝ) (p : K → R → ℝ) (d : K → I → ℝ) (w : K → ℝ) (F : ℝ) :
    (∑ k, w k * bill T B (p k) (d k)) + F < ∑ k, w k * bill A B (p k) (d k) ↔
      F < ∑ k, w k * savingValue A T B (p k) (d k) := by
  simp only [← bill_change ha ht, mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- Two sectors use each other's output. Halving the first input requirement
in the second sector saves 32 units of water and 56 of energy. At prices two
and one, any installation fee below 120 gives a strict saving. -/
example (F : ℝ) :
    let tech := fun a : ℝ ↦ Matrix.of fun i j : Bool ↦
      if i then (if j then 0 else a) else (if j then 1 / 2 else 0)
    let B := Matrix.of fun r i : Bool ↦
      if r then (if i then (3 : ℝ) else 2) else (if i then 5 else 4)
    let p := fun r : Bool ↦ if r then (2 : ℝ) else 1
    let d := fun i : Bool ↦ if i then (0 : ℝ) else 21
    bill (tech (1 / 4)) B p d + F < bill (tech (1 / 2)) B p d ↔ F < 120 := by
  intro tech B p d
  have hp (a : ℝ) (ha : 0 ≤ a) (hl : a < 1) :
      (∀ i j, 0 ≤ tech a i j) ∧ Productive (tech a) := by
    refine ⟨?_, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    all_goals norm_num [tech, Bool.forall_bool, mulVec, dotProduct, ha, hl]
  obtain ⟨ha, hpa⟩ := hp (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ht, hpt⟩ := hp (1 / 4) (by norm_num) (by norm_num)
  have hx : (1 - tech (1 / 2))⁻¹ *ᵥ d = fun i ↦ if i then 14 else 28 := by
    symm
    apply (output_iff ha hpa _ _).mp
    funext i
    cases i <;> norm_num [tech, d, mulVec, dotProduct]
  have hy : (1 - tech (1 / 4))⁻¹ *ᵥ d = fun i ↦ if i then 6 else 24 := by
    symm
    apply (output_iff ht hpt _ _).mp
    funext i
    cases i <;> norm_num [tech, d, mulVec, dotProduct]
  rw [(investment ((inverse_iff ha).mp hpa).1 ((inverse_iff ht).mp hpt).1 B p d F).1,
    ← bill_change ((inverse_iff ha).mp hpa).1 ((inverse_iff ht).mp hpt).1]
  simp only [bill, ← mulVec_mulVec, hx, hy]
  norm_num [B, p, mulVec, dotProduct]

end MathEconLibExamples.Leontief
