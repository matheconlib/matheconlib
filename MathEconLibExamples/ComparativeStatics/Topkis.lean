/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Tactic.Linarith

/-!
# Complementary inputs and joint supermodularity

A firm chooses two inputs from a fixed box. The signed net return per unit of the first
input varies. The second application uses joint supermodularity of the product objective.
-/

@[expose] public section

open MathEconLib.ComparativeStatics MathEconLib.Choice

namespace MathEconLibExamples.ComparativeStatics.Topkis

/-! ## Complementary inputs -/

/-- Profit with signed net return `t` per unit of the first input and complementarity `a * b`. -/
def complementaryInputs (x : ℤ × ℤ) (t : ℤ) : ℤ := x.1 * x.2 + t * x.1

/-- The feasible input bundles: both inputs between `0` and `10`. -/
def inputBox : Set (ℤ × ℤ) := Set.Icc (0, 0) (10, 10)

theorem complementaryInputs_supermodular (t : ℤ) (x y : ℤ × ℤ) :
    complementaryInputs x t + complementaryInputs y t ≤
      complementaryInputs (x ⊔ y) t + complementaryInputs (x ⊓ y) t := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [complementaryInputs, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hbd, inf_eq_left.mpr hac,
      inf_eq_left.mpr hbd]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hdb, inf_eq_left.mpr hac,
      inf_eq_right.mpr hdb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hdb)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hbd, inf_eq_right.mpr hca,
      inf_eq_left.mpr hbd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hbd)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hdb, inf_eq_right.mpr hca,
      inf_eq_right.mpr hdb]
    linarith

theorem complementaryInputs_increasingDifferences ⦃x y : ℤ × ℤ⦄ ⦃t t' : ℤ⦄ (hxy : x ≤ y)
    (ht : t ≤ t') :
    complementaryInputs y t + complementaryInputs x t' ≤
      complementaryInputs y t' + complementaryInputs x t := by
  simp only [complementaryInputs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.1) (sub_nonneg.mpr ht)]

/-- A higher net return raises the optimal input bundles in the strong set order. -/
theorem complementaryInputs_strongSetLE {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (complementaryInputs · t) inputBox)
      (ChoiceFunction.ofValue (complementaryInputs · t') inputBox) :=
  strongSetLE_ofValue_of_supermodular complementaryInputs_supermodular
    complementaryInputs_increasingDifferences ht (strongSetLE_Icc le_rfl le_rfl)

/-- A jointly supermodular objective on `ℤ × ℤ`: the action `x` and the parameter `t` are
complements. -/
example {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t) (Set.Icc 0 10))
      (ChoiceFunction.ofValue (fun x : ℤ ↦ x * t') (Set.Icc 0 10)) := by
  refine strongSetLE_ofValue_of_supermodular_prod (g := fun p : ℤ × ℤ ↦ p.1 * p.2)
    (fun ⟨a, s⟩ ⟨c, r⟩ ↦ ?_) ht (strongSetLE_Icc le_rfl le_rfl)
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total a c with hac | hca <;> rcases le_total s r with hsr | hrs
  · simp only [sup_eq_right.mpr hac, sup_eq_right.mpr hsr, inf_eq_left.mpr hac,
      inf_eq_left.mpr hsr]
    linarith
  · simp only [sup_eq_right.mpr hac, sup_eq_left.mpr hrs, inf_eq_left.mpr hac,
      inf_eq_right.mpr hrs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hrs)]
  · simp only [sup_eq_left.mpr hca, sup_eq_right.mpr hsr, inf_eq_right.mpr hca,
      inf_eq_left.mpr hsr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hsr)]
  · simp only [sup_eq_left.mpr hca, sup_eq_left.mpr hrs, inf_eq_right.mpr hca,
      inf_eq_right.mpr hrs]
    linarith

end MathEconLibExamples.ComparativeStatics.Topkis
