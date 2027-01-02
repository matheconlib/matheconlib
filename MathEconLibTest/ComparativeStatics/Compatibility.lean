/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib.ComparativeStatics

/-!
# API pins for monotone comparative statics

The comparative statics layer is young, so its public API is pinned here rather than in
`ApiStability.lean`. This file is a `module` that imports only the layer's umbrella, so it sees
only what the umbrella re-exports publicly, and a missing export fails the build. Each `example`
restates a public declaration with its full type and proves it by the declaration itself. The
final examples check the paper's real-valued form of Theorem 4 and its strict binders.
-/

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

universe u v w

namespace MathEconLibTest.ComparativeStatics.Compatibility

/-! ## Definitions -/

example : ∀ {X : Type u} [Lattice X], Preference X → Prop := @Quasisupermodular

example : ∀ {X : Type u} {T : Type v} [Preorder X] [Preorder T], (T → Preference X) → Prop :=
  @SingleCrossing

example : ∀ {X : Type u} [Lattice X] (R : Preference X),
    Quasisupermodular R ↔
      (∀ x y : X, x ⊓ y ≼[R] x → y ≼[R] x ⊔ y) ∧ ∀ x y : X, x ⊓ y ≺[R] x → y ≺[R] x ⊔ y :=
  @quasisupermodular_iff

example : ∀ {X : Type u} {T : Type v} [Preorder X] [Preorder T] (R : T → Preference X),
    SingleCrossing R ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → x ≼[R t] y → x ≼[R t'] y) ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → x ≺[R t] y → x ≺[R t'] y :=
  @singleCrossing_iff

example : ∀ {X : Type u} {V : Type w} [Lattice X] [Preorder V] {u : X → V},
    Quasisupermodular (Preference.ofUtility u) ↔
      (∀ x y, u (x ⊓ y) ≤ u x → u y ≤ u (x ⊔ y)) ∧
        ∀ x y, u (x ⊓ y) < u x → u y < u (x ⊔ y) :=
  @quasisupermodular_ofUtility_iff

example : ∀ {X : Type u} {T : Type v} {V : Type w} [Preorder X] [Preorder T] [Preorder V]
    {f : X → T → V},
    (SingleCrossing fun t ↦ Preference.ofUtility (f · t)) ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t ≤ f y t → f x t' ≤ f y t') ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t < f y t → f x t' < f y t' :=
  @singleCrossing_ofUtility_iff

example : ∀ {X : Type u} {T : Type v} [Preorder X] [Preorder T] (R : Preference X),
    SingleCrossing fun _ : T ↦ R :=
  @singleCrossing_const

example : ∀ {X : Type u} {T : Type v} [PartialOrder X] [PartialOrder T] {R : T → Preference X},
    SingleCrossing R ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → x ≼[R t] y → x ≼[R t'] y) ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → x ≺[R t] y → x ≺[R t'] y :=
  @singleCrossing_iff_lt

example : ∀ {X : Type u} [LinearOrder X] (R : Preference X), Quasisupermodular R :=
  @quasisupermodular_of_linearOrder

/-! ## Theorem 4 -/

example : ∀ {X : Type u} [Lattice X] {R R' : Preference X}, Quasisupermodular R' →
    (∀ ⦃x y : X⦄, x ≤ y → x ≼[R] y → x ≼[R'] y) →
    (∀ ⦃x y : X⦄, x ≤ y → x ≺[R] y → x ≺[R'] y) → ∀ {S S' : Set X}, StrongSetLE S S' →
      StrongSetLE (maximizers R S) (maximizers R' S') :=
  @Quasisupermodular.strongSetLE_maximizers

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    (∀ t, Quasisupermodular (R t)) → SingleCrossing R → ∀ {t t' : T}, t ≤ t' →
      ∀ {S S' : Set X}, StrongSetLE S S' →
        StrongSetLE (maximizers (R t) S) (maximizers (R t') S') :=
  @strongSetLE_maximizers

example : ∀ {X : Type u} [Lattice X] {R : CompletePreference X},
    (∀ ⦃S S' : Set X⦄, IsSublattice S → IsSublattice S' → StrongSetLE S S' →
      StrongSetLE (maximizers R S) (maximizers R S')) →
    Quasisupermodular (R : Preference X) :=
  @quasisupermodular_of_strongSetLE_maximizers

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → CompletePreference X},
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S : Set X⦄, IsSublattice S →
      StrongSetLE (maximizers (R t) S) (maximizers (R t') S)) →
    SingleCrossing fun t ↦ (R t : Preference X) :=
  @singleCrossing_of_strongSetLE_maximizers

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → CompletePreference X},
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S S' : Set X⦄, StrongSetLE S S' →
        StrongSetLE (maximizers (R t) S) (maximizers (R t') S')) ↔
      (∀ t, Quasisupermodular (R t : Preference X)) ∧
        SingleCrossing fun t ↦ (R t : Preference X) :=
  @strongSetLE_maximizers_iff

example : ∀ {X : Type u} {T : Type v} {V : Type w} [Lattice X] [Preorder T] [Preorder V]
    {f : X → T → V},
    (∀ t, Quasisupermodular (Preference.ofUtility (f · t))) →
    (SingleCrossing fun t ↦ Preference.ofUtility (f · t)) → ∀ {t t' : T}, t ≤ t' →
      ∀ {S S' : Set X}, StrongSetLE S S' →
        StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S') :=
  @strongSetLE_ofValue

example : ∀ {X : Type u} {T : Type v} {V : Type w} [Lattice X] [Preorder T] [Preorder V]
    [Std.Total (α := V) (· ≤ ·)] {f : X → T → V},
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S S' : Set X⦄, StrongSetLE S S' →
        StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S')) ↔
      (∀ t, Quasisupermodular (Preference.ofUtility (f · t))) ∧
        SingleCrossing fun t ↦ Preference.ofUtility (f · t) :=
  @strongSetLE_ofValue_iff

/-! ## Corollaries -/

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    (∀ t, Quasisupermodular (R t)) → SingleCrossing R → ∀ {S : Set X}, IsSublattice S →
      ∀ {t t' : T}, t ≤ t' → StrongSetLE (maximizers (R t) S) (maximizers (R t') S) :=
  @strongSetLE_maximizers_of_isSublattice

example : ∀ {X : Type u} [Lattice X] {R : Preference X}, Quasisupermodular R →
    ∀ {S : Set X}, IsSublattice S → IsSublattice (maximizers R S) :=
  @Quasisupermodular.isSublattice_maximizers

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    (∀ t, Quasisupermodular (R t)) → SingleCrossing R → ∀ {S : T → Set X},
      (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) → ∀ {x : T → X},
        (∀ t, maximizers (R t) (S t) = {x t}) → Monotone x :=
  @monotone_of_maximizers_eq_singleton

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    (∀ t, Quasisupermodular (R t)) → SingleCrossing R → ∀ {S : T → Set X},
    (∀ ⦃s t : T⦄, s ≤ t → StrongSetLE (S s) (S t)) →
    ∀ {D : Set T} {x y : T → X}, Monotone y → Set.EqOn y x D →
    (∀ s, y s ∈ maximizers (R s) (S s)) → ∀ (t : T) (a : X),
      (∃ z : T → X, Monotone z ∧ Set.EqOn z x D ∧
        (∀ s, z s ∈ maximizers (R s) (S s)) ∧ z t = a) ↔
        a ∈ maximizers (R t) (S t) ∧ (∀ s ∈ D, s ≤ t → x s ≤ a) ∧
          (∀ s ∈ D, t ≤ s → a ≤ x s) :=
  @exists_monotone_maximizer_eq_iff

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → Preference X},
    (∀ t, Quasisupermodular (R t)) → SingleCrossing R → ∀ {S : T → Set X},
    (∀ ⦃s t : T⦄, s ≤ t → StrongSetLE (S s) (S t)) →
    ∀ {D : Set T} {x y : T → X}, Monotone y → Set.EqOn y x D →
    (∀ s, y s ∈ maximizers (R s) (S s)) →
      ((∃! z : T → X, Monotone z ∧ Set.EqOn z x D ∧ ∀ s, z s ∈ maximizers (R s) (S s)) ↔
        ∀ t, ∀ a ∈ maximizers (R t) (S t), (∀ s ∈ D, s ≤ t → x s ≤ a) →
          (∀ s ∈ D, t ≤ s → a ≤ x s) → a = y t) :=
  @unique_monotone_maximizer_iff

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → CompletePreference X},
    (∀ t, Quasisupermodular (R t : Preference X)) →
    (SingleCrossing fun t ↦ (R t : Preference X)) → ∀ {S : T → Set X},
      (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) →
      (∀ t, (S t).Finite) → (∀ t, (S t).Nonempty) →
      ∀ {D : Set T} {x : T → X}, MonotoneOn x D →
        (∀ t ∈ D, x t ∈ maximizers (R t) (S t)) →
        ∃ y : T → X, IsLeast {z | Monotone z ∧ Set.EqOn z x D ∧
          ∀ t, z t ∈ maximizers (R t) (S t)} y :=
  @exists_least_monotone_maximizer_extension

example : ∀ {X : Type u} {T : Type v} [Lattice X] [Preorder T] {R : T → CompletePreference X},
    (∀ t, Quasisupermodular (R t : Preference X)) →
    (SingleCrossing fun t ↦ (R t : Preference X)) → ∀ {S : T → Set X},
      (∀ ⦃t t' : T⦄, t ≤ t' → StrongSetLE (S t) (S t')) →
      (∀ t, (S t).Finite) → (∀ t, (S t).Nonempty) →
      ∀ {D : Set T} {x : T → X}, MonotoneOn x D →
        (∀ t ∈ D, x t ∈ maximizers (R t) (S t)) →
        ∃ y : T → X, IsGreatest {z | Monotone z ∧ Set.EqOn z x D ∧
          ∀ t, z t ∈ maximizers (R t) (S t)} y :=
  @exists_greatest_monotone_maximizer_extension

/-! ## The paper's statement -/

/-- Theorem 4 for a real-valued objective, with the paper's `≤` and `<` clauses. -/
example {X : Type u} {T : Type v} [Lattice X] [Preorder T] {f : X → T → ℝ} :
    (∀ ⦃t t' : T⦄, t ≤ t' → ∀ ⦃S S' : Set X⦄, StrongSetLE S S' →
        StrongSetLE (ChoiceFunction.ofValue (f · t) S) (ChoiceFunction.ofValue (f · t') S')) ↔
      (∀ t, (∀ x y, f (x ⊓ y) t ≤ f x t → f y t ≤ f (x ⊔ y) t) ∧
          ∀ x y, f (x ⊓ y) t < f x t → f y t < f (x ⊔ y) t) ∧
        (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t ≤ f y t → f x t' ≤ f y t') ∧
          ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x ≤ y → t ≤ t' → f x t < f y t → f x t' < f y t' := by
  simpa only [quasisupermodular_ofUtility_iff, singleCrossing_ofUtility_iff] using
    strongSetLE_ofValue_iff (f := f)

/-- With partially ordered parameters, single crossing of a real-valued objective may be stated
with the paper's strict binders `x < y` and `t < t'`. -/
example {X : Type u} {T : Type v} [Lattice X] [PartialOrder T] {f : X → T → ℝ} :
    (SingleCrossing fun t ↦ Preference.ofUtility (f · t)) ↔
      (∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → f x t ≤ f y t → f x t' ≤ f y t') ∧
        ∀ ⦃x y : X⦄ ⦃t t' : T⦄, x < y → t < t' → f x t < f y t → f x t' < f y t' := by
  simpa only [Preference.ofUtility_le_iff, Preference.ofUtility_lt_iff] using
    singleCrossing_iff_lt (R := fun t ↦ Preference.ofUtility (f · t))

end MathEconLibTest.ComparativeStatics.Compatibility
