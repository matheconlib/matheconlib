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

open MathEconLib.Auction.Affiliation MathEconLib.Probability in
example {α : Type*} [Fintype α] (d : FinDist α)
    (E : Set α) [DecidablePred (· ∈ E)] (hE : 0 < d.probEvent E) (g : α → ℝ) :
    (d.conditionalOn E hE).expect g = condExpOn (⇑d) g (Finset.univ.filter (· ∈ E)) :=
  expect_conditionalOn_eq_condExpOn d E hE g
