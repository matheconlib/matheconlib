/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Tactic.Linarith

/-!
# Cardinal conditions for monotone comparative statics: pins and examples

The `example`s in the first part restate each public declaration of
`MathEconLib.ComparativeStatics.Topkis` with its full type, through the layer's umbrella only.

`complementaryInputs` is a checked application: a firm chooses two complementary inputs from a
fixed box, and the price of the first input's output rises. The objective is supermodular in the
inputs and has increasing differences in the first input and the price, so the sets of optimal
input bundles rise in the strong set order.

`notIncreasingDifferences` shows that the bridge is one-way: it has the single crossing property
but not increasing differences.
-/

@[expose] public section

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

universe u v w

namespace MathEconLibTest.ComparativeStatics.Topkis

/-! ## API pins -/

example : ∀ {X : Type u} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] {u : X → V},
    (∀ x y, u x + u y ≤ u (x ⊔ y) + u (x ⊓ y)) → Quasisupermodular (Preference.ofUtility u) :=
  @quasisupermodular_ofUtility_of_supermodular

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Preorder X] [Preorder T] {f : X → T → V},
    (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t) →
      SingleCrossing fun t ↦ Preference.ofUtility (f · t) :=
  @singleCrossing_ofUtility_of_increasingDifferences

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [Lattice X] [Lattice T] {g : X × T → V},
    (∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) → ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' →
      g (y, t) + g (x, t') ≤ g (y, t') + g (x, t) :=
  @increasingDifferences_of_supermodular_prod

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Preorder T] {f : X → T → V},
    (∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t) →
    (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t) →
    ∀ {t t' : T}, t ≤ t' → ∀ {S S' : Set X}, StrongSetLE S S' →
      StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  @strongSetLE_ofValue_of_supermodular

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Preorder T] {f : X → T → V},
    (∀ t x y, f x t + f y t ≤ f (x ⊔ y) t + f (x ⊓ y) t) →
    (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f y t + f x t' ≤ f y t' + f x t) →
    ∀ {S : T → Set X}, (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
      (∀ t, ChoiceFunction.ofValue (f · t) (S t) = {x t}) → Monotone x :=
  @monotone_of_ofValue_eq_singleton_of_supermodular

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Lattice T] {g : X × T → V},
    (∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) → ∀ {t t' : T}, t ≤ t' → ∀ {S S' : Set X},
      StrongSetLE S S' →
        StrongSetLE (ChoiceFunction.ofValue (fun x ↦ g (x, t)) S)
          (ChoiceFunction.ofValue (fun x ↦ g (x, t')) S') :=
  @strongSetLE_ofValue_of_supermodular_prod

/-! ## Complementary inputs -/

/-- Profit from input levels `x = (a, b)` at output price `t` for the first input: the inputs are
complements, through the term `a * b`, and the first input earns `t * a`. -/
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

/-- A higher output price raises the optimal input bundles in the strong set order. -/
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

/-! ## The bridge is one-way -/

/-- Choosing `true` pays `2` at the low parameter `false` and `1` at the high parameter `true`;
choosing `false` pays `0`. The larger action stays strictly better, but its advantage shrinks. -/
def notIncreasingDifferences (x t : Bool) : ℤ := if x then (if t then 1 else 2) else 0

/-- `notIncreasingDifferences` has the single crossing property. -/
example : SingleCrossing fun t ↦ Preference.ofUtility (notIncreasingDifferences · t) := by
  rw [singleCrossing_ofUtility_iff]
  decide

/-- `notIncreasingDifferences` does not have increasing differences. -/
example : ¬ ∀ ⦃x y : Bool⦄ ⦃t t' : Bool⦄, x ≤ y → t ≤ t' →
    notIncreasingDifferences y t + notIncreasingDifferences x t' ≤
      notIncreasingDifferences y t' + notIncreasingDifferences x t := by
  decide

end MathEconLibTest.ComparativeStatics.Topkis
