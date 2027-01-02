/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics

/-!
# Cardinal conditions for monotone comparative statics: pins and counterexample

The `example`s in the first part restate each public declaration of
`MathEconLib.ComparativeStatics.Topkis` with its full type, through the layer's umbrella only.

Both implications of the bridge are one-way. `diamond` is quasisupermodular but not supermodular,
and `notIncreasingDifferences` has the single crossing property but not increasing differences.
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

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Lattice T] {g : X × T → V},
    (∀ p q, g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) → ∀ {S : T → Set X},
      (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
        (∀ t, ChoiceFunction.ofValue (fun y ↦ g (y, t)) (S t) = {x t}) → Monotone x :=
  @monotone_of_ofValue_eq_singleton_of_supermodular_prod

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Lattice X] [Lattice T] {g : X × T → V} {S : T → Set X},
    IsSublattice {p : X × T | p.1 ∈ S p.2} →
    (∀ p q : X × T, p.1 ∈ S p.2 → q.1 ∈ S q.2 → g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) →
    ∀ {v : T → V}, (∀ t, IsGreatest ((fun x ↦ g (x, t)) '' S t) (v t)) →
      ∀ s t : T, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) :=
  @supermodular_of_isGreatest_image

example : ∀ {X : Type u} {T : Type v} {W : Type w} [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] [Lattice X] [Lattice T] {g : X × T → W} {S : T → Set X},
    IsSublattice {p : X × T | p.1 ∈ S p.2} →
    (∀ p q : X × T, p.1 ∈ S p.2 → q.1 ∈ S q.2 → g p + g q ≤ g (p ⊔ q) + g (p ⊓ q)) →
    ∀ {v : T → W}, (∀ t, IsLUB ((fun x ↦ g (x, t)) '' S t) (v t)) →
      ∀ s t : T, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) :=
  @supermodular_of_isLUB_image

/-! ## The bridge is one-way -/

/-- On the diamond `Bool × Bool`, the bottom is worth `0`, either atom alone `10`, and the top
`11`. The two atoms are substitutes, but moving up always strictly helps. -/
def diamond (p : Bool × Bool) : ℤ :=
  (if p.1 then 10 else 0) + (if p.2 then 10 else 0) - (if p.1 && p.2 then 9 else 0)

/-- `diamond` is quasisupermodular. -/
example : Quasisupermodular (Preference.ofUtility diamond) := by
  rw [quasisupermodular_ofUtility_iff]
  decide

/-- `diamond` is not supermodular: the two atoms are worth `20`, their meet and join `11`. -/
example : ¬ ∀ x y : Bool × Bool, diamond x + diamond y ≤ diamond (x ⊔ y) + diamond (x ⊓ y) := by
  decide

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
