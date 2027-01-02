/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.ComparativeStatics

/-!
# Strict single crossing

Pin the public preference and utility statements and test a tied selection.
-/

-- This module contains only test examples.
set_option linter.privateModule false

namespace MathEconLibTest.ComparativeStatics.StrictSingleCrossing

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

universe u v w

example : ∀ {X : Type u} {T : Type v} [Preorder X] [Preorder T], (T → Preference X) → Prop :=
  @StrictSingleCrossing

example : ∀ {X : Type u} {T : Type v} {V : Type w} [Preorder X] [Preorder T] [Preorder V]
    {f : X → T → V},
    (StrictSingleCrossing fun t ↦ Preference.ofUtility (f · t)) ↔
      ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → f x t ≤ f y t → f x t' < f y t' :=
  @strictSingleCrossing_ofUtility_iff

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    StrictSingleCrossing R → ∀ {t t' : T}, t < t' → Quasisupermodular (R t') →
      ∀ {S S' : Set X}, StrongSetLE S S' → ∀ {x y : X},
        x ∈ maximizers (R t) S → y ∈ maximizers (R t') S' → x ≤ y :=
  @StrictSingleCrossing.le_of_mem_maximizers

example : ∀ {X : Type u} {T : Type v} [Lattice X] [PartialOrder T] {R : T → Preference X},
    StrictSingleCrossing R → (∀ t, Quasisupermodular (R t)) → ∀ {S : T → Set X},
      (∀ ⦃t t' : T⦄, t < t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
        (∀ t, x t ∈ maximizers (R t) (S t)) → Monotone x :=
  @StrictSingleCrossing.monotone_selection

example : ∀ {X : Type u} {T : Type v} {V : Type w} [AddCommMonoid V] [PartialOrder V]
    [IsOrderedCancelAddMonoid V] [Preorder X] [Preorder T] {f : X → T → V},
    (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → f y t + f x t' < f y t' + f x t) →
      StrictSingleCrossing fun t ↦ Preference.ofUtility (f · t) :=
  @strictSingleCrossing_ofUtility_of_strictIncreasingDifferences

local notation "tied" => (fun _ : Bool ↦ Preference.ofUtility fun _ : Bool ↦ (0 : ℕ))

example : SingleCrossing tied := singleCrossing_const _

example : ¬ StrictSingleCrossing tied := by
  intro h
  exact (h (x := false) (y := true) (t := false) (t' := true)
    (by decide) (by decide) (le_refl (0 : ℕ))).2 (le_refl (0 : ℕ))

example : (∀ t, (!t) ∈ maximizers (tied t) Set.univ) ∧ ¬ Monotone (fun t : Bool ↦ !t) := by
  constructor
  · intro t
    exact (mem_maximizers _).mpr ⟨Set.mem_univ _, fun _ _ ↦ le_refl (0 : ℕ)⟩
  · intro h
    exact (by decide : ¬ true ≤ false) (h (show false ≤ true by decide))

end MathEconLibTest.ComparativeStatics.StrictSingleCrossing
