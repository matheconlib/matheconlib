/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary examples and applications for the cardinal Topkis bridge

The cardinal hypotheses of Topkis (1978) are strictly stronger than the ordinal hypotheses of
Milgrom and Shannon (1994):

* `diamond` is quasisupermodular but not supermodular: each coordinate alone is worth `10`,
  both together only `11`, so the cardinal inequality fails at the two atoms while every
  ordinal comparison still goes the right way.
* `shrinkingGain` has the single crossing property but not increasing differences: the larger
  action stays strictly better, but its gain shrinks from `10` to `1`.

Positive controls: `multiplicative` is supermodular at every parameter, has increasing
differences, and its maximizers rise by the composed theorem; `complementaryInputs` is a
checked application (a firm choosing two complementary inputs, optimal bundles rising in the
strong set order with the output price); a jointly supermodular objective on `ℤ × ℤ` applies
the product form. The `example`s restate each public declaration with its full type through
the `MathEconLib.ComparativeStatics` umbrella only, pinning the API — in particular that
values need only be an ordered cancellative additive commutative monoid, so `ℕ`-valued
objectives are covered.
-/

@[expose] public section

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

universe u v w

namespace MathEconLibTest.ComparativeStatics.Topkis

/-! ## API pins -/

example : ∀ {X : Type u} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] {u : X → V},
    Supermodular u → Quasisupermodular (Preference.ofUtility u) :=
  @Supermodular.quasisupermodular

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Preorder X] [Preorder T] {f : X → T → V},
    IncreasingDifferences f → SingleCrossing fun t ↦ Preference.ofUtility (f · t) :=
  @IncreasingDifferences.singleCrossing

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [Lattice X] [Lattice T] {g : X × T → V},
    Supermodular g → IncreasingDifferences fun x t ↦ g (x, t) :=
  @Supermodular.increasingDifferences_prod

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Preorder T] {f : X → T → V},
    (∀ t, Supermodular (f · t)) → IncreasingDifferences f →
    ∀ {t t' : T}, t ≤ t' → ∀ {S S' : Set X}, StrongSetLE S S' →
      StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  @strongSetLE_ofValue_of_supermodular_of_increasingDifferences

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Lattice T] {g : X × T → V},
    Supermodular g → ∀ {t t' : T}, t ≤ t' → ∀ {S S' : Set X}, StrongSetLE S S' →
      StrongSetLE (ChoiceFunction.ofValue (fun x ↦ g (x, t)) S)
        (ChoiceFunction.ofValue (fun x ↦ g (x, t')) S') :=
  @strongSetLE_ofValue_of_supermodular_prod

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Preorder T] {f : X → T → V},
    (∀ t, Supermodular (f · t)) → IncreasingDifferences f →
    ∀ {S : T → Set X}, (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
      (∀ t, maximizers (Preference.ofUtility (f · t)) (S t) = {x t}) → Monotone x :=
  @monotone_of_maximizers_eq_singleton_of_cardinal

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Lattice T] {g : X × T → V},
    Supermodular g →
    ∀ {S : T → Set X}, (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
      (∀ t, maximizers (Preference.ofUtility fun y ↦ g (y, t)) (S t) = {x t}) → Monotone x :=
  @monotone_of_maximizers_eq_singleton_of_supermodular_prod

/-! ## Quasisupermodular but not supermodular -/

/-- On the diamond `Bool × Bool`: nothing is worth `0`, either atom alone `10`, both `11`. -/
def diamond (p : Bool × Bool) : ℝ :=
  (if p.1 then 10 else 0) + (if p.2 then 10 else 0) - (if p.1 && p.2 then 9 else 0)

theorem quasisupermodular_diamond : Quasisupermodular (Preference.ofUtility diamond) := by
  rw [quasisupermodular_ofUtility_iff]
  constructor <;> intro x y <;> obtain ⟨a, b⟩ := x <;> obtain ⟨c, d⟩ := y <;>
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diamond]

theorem not_supermodular_diamond : ¬Supermodular diamond := by
  intro h
  have h' := h (true, false) (false, true)
  norm_num [diamond] at h'

/-! ## Single crossing but not increasing differences -/

/-- The larger action is worth `10` at the low parameter and `1` at the high parameter; the
smaller action is always worth `0`. -/
def shrinkingGain (x t : Bool) : ℝ := if x then if t then 1 else 10 else 0

theorem singleCrossing_shrinkingGain :
    SingleCrossing fun t ↦ Preference.ofUtility (shrinkingGain · t) := by
  rw [singleCrossing_ofUtility_iff]
  constructor <;> intro x y t t' hxy ht <;> cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [shrinkingGain, Bool.le_iff_imp]

theorem not_increasingDifferences_shrinkingGain : ¬IncreasingDifferences shrinkingGain := by
  intro h
  have h' := h (x := false) (y := true) (t := false) (t' := true) (by decide) (by decide)
  norm_num [shrinkingGain] at h'

/-! ## Positive control -/

/-- The larger action pays the parameter multiplier: `1` at the low parameter, `2` at the
high parameter. -/
def multiplicative (x t : Bool) : ℝ := (if x then 1 else 0) * (if t then 2 else 1)

theorem supermodular_multiplicative (t : Bool) : Supermodular (multiplicative · t) := by
  intro x y
  cases x <;> cases y <;> cases t <;> norm_num [multiplicative]

theorem increasingDifferences_multiplicative : IncreasingDifferences multiplicative := by
  intro x y t t' hxy ht
  cases x <;> cases y <;> cases t <;> cases t' <;>
    simp_all [multiplicative, Bool.le_iff_imp]
  norm_num

/-- Topkis's conclusion for `multiplicative`, through the bridge: maximizers on the whole
action set rise in the strong set order from the low parameter to the high parameter. -/
theorem strongSetLE_multiplicative :
    StrongSetLE (ChoiceFunction.ofValue (multiplicative · false) Set.univ)
      (ChoiceFunction.ofValue (multiplicative · true) Set.univ) :=
  strongSetLE_ofValue_of_supermodular_of_increasingDifferences supermodular_multiplicative
    increasingDifferences_multiplicative (by decide) (fun _ _ _ _ ↦ ⟨trivial, trivial⟩)

/-- The same control with `ℕ` values: no subtraction or total order on values is needed. -/
example : IncreasingDifferences
    (fun x t : Bool ↦ (if x then if t then 2 else 1 else 0 : ℕ)) := by
  intro x y t t' hxy ht
  cases x <;> cases y <;> cases t <;> cases t' <;> simp_all [Bool.le_iff_imp]

/-! ## Complementary inputs -/

/-- Profit from input levels `x = (a, b)` at output price `t` for the first input: the inputs
are complements, through the term `a * b`, and the first input earns `t * a`. -/
def complementaryInputs (x : ℤ × ℤ) (t : ℤ) : ℤ := x.1 * x.2 + t * x.1

/-- The feasible input bundles: both inputs between `0` and `10`. -/
def inputBox : Set (ℤ × ℤ) := Set.Icc (0, 0) (10, 10)

theorem complementaryInputs_supermodular (t : ℤ) :
    Supermodular (complementaryInputs · t) := by
  intro x y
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

theorem complementaryInputs_increasingDifferences :
    IncreasingDifferences complementaryInputs := by
  intro x y t t' hxy ht
  simp only [complementaryInputs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.1) (sub_nonneg.mpr ht)]

/-- A higher output price raises the optimal input bundles in the strong set order. -/
theorem complementaryInputs_strongSetLE {t t' : ℤ} (ht : t ≤ t') :
    StrongSetLE (ChoiceFunction.ofValue (complementaryInputs · t) inputBox)
      (ChoiceFunction.ofValue (complementaryInputs · t') inputBox) :=
  strongSetLE_ofValue_of_supermodular_of_increasingDifferences
    complementaryInputs_supermodular complementaryInputs_increasingDifferences ht
    (strongSetLE_Icc le_rfl le_rfl)

/-- A jointly supermodular objective on `ℤ × ℤ`: the action `x` and the parameter `t` are
complements, so maximizers rise with `t` by the product form. -/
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

end MathEconLibTest.ComparativeStatics.Topkis
