/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! # Public API pins for weighted event comparison -/

open Finset MathEconLib MathEconLib.Auction.Affiliation

universe u

example : ∀ {α : Type u} [DistribLattice α] {f g : α → ℝ} {A B : Finset α},
    StrongSetLE (A : Set α) (B : Set α) →
    (∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x) → MonotoneOn g ((A : Set α) ∪ (B : Set α)) →
    (∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) →
    (∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤
      (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x) :=
  @sum_mul_sum_le_of_strongSetLE

example : ∀ {α : Type u} [DistribLattice α] {f g : α → ℝ} {A B : Finset α},
    StrongSetLE (A : Set α) (B : Set α) →
    (∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x) → MonotoneOn g ((A : Set α) ∪ (B : Set α)) →
    (∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) →
    (0 < ∑ x ∈ A, f x) → (0 < ∑ x ∈ B, f x) →
    condExpOn f g A ≤ condExpOn f g B :=
  @condExpOn_le_condExpOn_of_strongSetLE

example {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)} {I : Finset (Fin n)}
    {s t : ↥I → ℝ} (hf : Affiliated f) (h0 : ∀ x ∈ S, 0 ≤ f x)
    (hS : IsSublattice (S : Set (Fin n → ℝ))) (hg : MonotoneOn g (S : Set (Fin n → ℝ)))
    (hst : s ≤ t) (hs : 0 < ∑ x ∈ signalBlockSlice S I s, f x)
    (ht : 0 < ∑ x ∈ signalBlockSlice S I t, f x) :
    condExpOn f g (signalBlockSlice S I s) ≤ condExpOn f g (signalBlockSlice S I t) :=
  condExpOn_signalBlockSlice_le_of_affiliated hf h0 hS hg hst hs ht
