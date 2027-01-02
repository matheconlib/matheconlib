/-
Copyright (c) 2026 Sven Benson, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Yuanhongde Wang
-/
module

public import MathEconLib.ComparativeStatics

/-!
# Cardinal conditions for monotone comparative statics: pins and counterexample

The `example`s in the first part restate each public declaration of
`MathEconLib.ComparativeStatics.Topkis` with its full type, through the layer's umbrella only.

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

example : ∀ {X : Type u} {W : Type w} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] [LinearOrder X] {u v : X → W} {S T : Set X},
    (∀ c : X → W, StrongSetLE (ChoiceFunction.ofValue (fun z ↦ u z - c z) S)
      (ChoiceFunction.ofValue (fun z ↦ v z - c z) T)) ↔
      StrongSetLE S T ∧ MonotoneOn (fun z ↦ v z - u z) (S ∩ T) :=
  @strongSetLE_ofValue_sub_iff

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

/-! ## Common charges on fixed menus -/

/-- The single crossing example above can reverse the strong set comparison once a common
charge is allowed. On the full menu the payoff change falls from zero to minus one. -/
example : ∃ c : Bool → ℤ, ¬ StrongSetLE
    (ChoiceFunction.ofValue (fun z ↦ notIncreasingDifferences z false - c z) Set.univ)
    (ChoiceFunction.ofValue (fun z ↦ notIncreasingDifferences z true - c z) Set.univ) := by
  apply Classical.byContradiction
  intro h
  have hall := not_exists_not.mp h
  have hm := ((strongSetLE_ofValue_sub_iff (u := (notIncreasingDifferences · false))
    (v := (notIncreasingDifferences · true))).mp hall).2
  have hbad := hm (a := false) (b := true) (by simp) (by simp) (by decide)
  exact (by decide : ¬ (0 : ℤ) ≤ -1) hbad

/-- A price floor excludes action zero from the second menu. Its high second payoff would
break global increasing differences, but any common fee still orders the unique choices. -/
example (c : ℤ → ℤ) {x y : ℤ}
    (hx : ChoiceFunction.ofValue (fun z ↦ 0 - c z) (Set.Icc 0 2) = {x})
    (hy : ChoiceFunction.ofValue (fun z ↦ (if z = 0 then 5 else z) - c z)
      (Set.Icc 1 3) = {y}) : x ≤ y := by
  have hm : MonotoneOn (fun z : ℤ ↦ (if z = 0 then 5 else z) - 0)
      (Set.Icc 0 2 ∩ Set.Icc 1 3) := by
    intro a ha b hb hab
    have ha' : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha.2.1)
    have hb' : b ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hb.2.1)
    simpa [ha', hb'] using hab
  have hs := (strongSetLE_ofValue_sub_iff (u := fun _ ↦ 0)
    (v := fun z : ℤ ↦ if z = 0 then 5 else z)).mpr
      ⟨strongSetLE_Icc (by decide : (0 : ℤ) ≤ 1) (by decide : (2 : ℤ) ≤ 3), hm⟩ c
  rwa [hx, hy, strongSetLE_singleton_iff] at hs

end MathEconLibTest.ComparativeStatics.Topkis
