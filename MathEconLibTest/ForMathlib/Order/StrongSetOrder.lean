/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib.ForMathlib.Order.StrongSetOrder

/-!
# Strong set order: API pins and boundary checks

This `module` client imports only the general order module. The empty set lies below and above
every set, so the strong set order is not transitive. A set lies below itself only when it is a
sublattice.
-/

universe u

namespace MathEconLibTest.Order.StrongSetOrder

/-! ## API pins -/

example : ∀ {X : Type u} [Lattice X], Set X → Set X → Prop := @StrongSetLE

example : ∀ {X : Type u} [Lattice X] {A B : Set X} {a b : X}, StrongSetLE A B → a ∈ A → b ∈ B →
    a ⊓ b ∈ A :=
  @StrongSetLE.inf_mem

example : ∀ {X : Type u} [Lattice X] {A B : Set X} {a b : X}, StrongSetLE A B → a ∈ A → b ∈ B →
    a ⊔ b ∈ B :=
  @StrongSetLE.sup_mem

example : ∀ {X : Type u} [Lattice X] {A B C : Set X}, StrongSetLE A B → StrongSetLE B C →
    B.Nonempty → StrongSetLE A C :=
  @StrongSetLE.trans

example : ∀ {X : Type u} [Lattice X] {A B C D : Set X}, StrongSetLE A B → StrongSetLE C D →
    StrongSetLE (A ∩ C) (B ∩ D) :=
  @StrongSetLE.inter

example : ∀ {X : Type u} [Lattice X] (B : Set X), StrongSetLE ∅ B := @empty_strongSetLE

example : ∀ {X : Type u} [Lattice X] (A : Set X), StrongSetLE A ∅ := @strongSetLE_empty

example : ∀ {X : Type u} [Lattice X] {S : Set X}, StrongSetLE S S ↔ IsSublattice S :=
  @strongSetLE_self_iff

example : ∀ {X : Type u} [Lattice X] {S : Set X}, StrongSetLE S S → IsSublattice S :=
  @StrongSetLE.isSublattice

example : ∀ {X : Type u} [Lattice X] {S : Set X}, IsSublattice S → StrongSetLE S S :=
  @IsSublattice.strongSetLE_self

example : ∀ {X : Type u} [Lattice X] {a b : X}, StrongSetLE {a} {b} ↔ a ≤ b :=
  @strongSetLE_singleton_iff

example : ∀ {X : Type u} [Lattice X] {a a' : X}, a ≤ a' →
    StrongSetLE (Set.Ici a) (Set.Ici a') :=
  @strongSetLE_Ici

example : ∀ {X : Type u} [Lattice X] {b b' : X}, b ≤ b' →
    StrongSetLE (Set.Iic b) (Set.Iic b') :=
  @strongSetLE_Iic

example : ∀ {X : Type u} [Lattice X] {a a' b b' : X}, a ≤ a' → b ≤ b' →
    StrongSetLE (Set.Icc a b) (Set.Icc a' b') :=
  @strongSetLE_Icc

example : ∀ {X : Type u} [Lattice X] (a b : X), StrongSetLE ({a ⊓ b, a} : Set X) {b, a ⊔ b} :=
  @strongSetLE_pair_inf_sup

example : ∀ {X : Type u} [SemilatticeSup X] {S : Set X}, IsChain (· ≤ ·) S → SupClosed S :=
  @IsChain.supClosed

example : ∀ {X : Type u} [SemilatticeInf X] {S : Set X}, IsChain (· ≥ ·) S → InfClosed S :=
  @IsChain.infClosed

example : ∀ {X : Type u} [Lattice X] {S : Set X}, IsChain (· ≤ ·) S → IsSublattice S :=
  @IsChain.isSublattice

/-! ## Boundary checks -/

/-- The empty set lies below and above every set. -/
example {X : Type u} [Lattice X] (A : Set X) : StrongSetLE ∅ A ∧ StrongSetLE A ∅ := by simp

/-- Transitivity fails through the empty set. -/
example : StrongSetLE ({1} : Set ℕ) ∅ ∧ StrongSetLE (∅ : Set ℕ) {0} ∧
    ¬StrongSetLE ({1} : Set ℕ) {0} := by
  simp

/-- The two atoms of `Bool × Bool` do not form a sublattice, so this set does not lie below
itself. -/
example : ¬StrongSetLE ({(true, false), (false, true)} : Set (Bool × Bool))
    {(true, false), (false, true)} := by
  intro h
  have hsup := h.sup_mem (a := (true, false)) (b := (false, true)) (by simp) (by simp)
  rw [show ((true, false) ⊔ (false, true) : Bool × Bool) = (true, true) from rfl] at hsup
  simp at hsup

/-- A chain for `≤` is closed under meets through `IsChain.symm`. -/
example {X : Type u} [SemilatticeInf X] {S : Set X} (hS : IsChain (· ≤ ·) S) : InfClosed S :=
  hS.symm.infClosed

/-- A two-point chain lies below itself. -/
example {X : Type u} [Lattice X] {a b : X} (h : a ≤ b) : StrongSetLE ({a, b} : Set X) {a, b} :=
  (IsChain.pair h).isSublattice.strongSetLE_self

end MathEconLibTest.Order.StrongSetOrder
