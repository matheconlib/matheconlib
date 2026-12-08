/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import MathEconLibExamples.Auction.Affiliation.WeightedEvents

/-! # Public API pins and boundary checks for weighted event comparison -/

open Finset MathEconLib MathEconLib.Auction.Affiliation

universe u

example : ∀ {α : Type u} [DistribLattice α] {f g : α → ℝ} {A B : Finset α},
    StrongSetLE (A : Set α) (B : Set α) →
    (∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x) → Monotone g →
    (∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) →
    (∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤
      (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x) :=
  @sum_mul_sum_le_of_strongSetLE

example : ∀ {α : Type u} [DistribLattice α] {f g : α → ℝ} {A B : Finset α},
    StrongSetLE (A : Set α) (B : Set α) →
    (∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x) → Monotone g →
    (∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) →
    (0 < ∑ x ∈ A, f x) → (0 < ∑ x ∈ B, f x) →
    condExpOn f g A ≤ condExpOn f g B :=
  @condExpOn_le_condExpOn_of_strongSetLE

-- Empty events do not require division or a nonempty ambient sublattice.
example {α : Type u} [DistribLattice α] (B : Finset α) (g : α → ℝ) (hg : Monotone g) :
    (∑ x ∈ (∅ : Finset α), g x * (1 : ℝ)) * (∑ _x ∈ B, (1 : ℝ)) ≤
      (∑ x ∈ B, g x * (1 : ℝ)) * (∑ _x ∈ (∅ : Finset α), (1 : ℝ)) := by
  apply sum_mul_sum_le_of_strongSetLE (A := (∅ : Finset α)) (B := B)
    (f := fun _ ↦ 1) (g := g)
  · exact empty_strongSetLE (B : Set α)
  · intro x _
    exact zero_le_one
  · exact hg
  · simp

-- Zero total mass is not a genuine posterior, even for a nonempty event.
example : ¬ (0 < ∑ _x ∈ ({0} : Finset (Fin 2)), (0 : ℝ)) := by simp

example : condExpOn (fun _ : Fin 2 ↦ 0) (fun _ ↦ (7 : ℝ)) {0} = 0 := by
  simp [condExpOn]

open MathEconLib.Auction.Affiliation.WeightedEventExamples

example : condExpOn weight payoff lowerBox ≤ condExpOn weight payoff upperBox := boxes_condExp_le

example : condExpOn weight payoff lowerFiber ≤ condExpOn weight payoff upperFiber :=
  fibers_condExp_le

-- Also check an empty upper event: the cross-multiplied inequality is vacuous.
example {α : Type u} [DistribLattice α] (A : Finset α) (g : α → ℝ) (hg : Monotone g) :
    (∑ x ∈ A, g x * (1 : ℝ)) * (∑ _x ∈ (∅ : Finset α), (1 : ℝ)) ≤
      (∑ x ∈ (∅ : Finset α), g x * (1 : ℝ)) * (∑ _x ∈ A, (1 : ℝ)) := by
  apply sum_mul_sum_le_of_strongSetLE (A := A) (B := (∅ : Finset α))
    (f := fun _ ↦ 1) (g := g)
  · exact strongSetLE_empty (A : Set α)
  · intro x _
    exact zero_le_one
  · exact hg
  · simp

example : condExpOn weight payoff lowerBox = -(3 / 2) ∧
    condExpOn weight payoff upperBox = 3 / 2 :=
  box_condExp_values

-- Pin the actual report fibers, not merely the numerical singleton comparison.
example : (∀ x : Fin 2 × Fin 2, x ∈ ({(1, 0)} : Finset (Fin 2 × Fin 2)) ↔ report x = 1) ∧
    (∀ x : Fin 2 × Fin 2, x ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)) ↔ report x = 2) := by
  decide

example : Monotone report ∧
    report ((1, 0) ⊔ (0, 1)) ≠ report (1, 0) ⊔ report (0, 1) ∧
    condExpOn (fun _ ↦ 1) (fun x : Fin 2 × Fin 2 ↦ (x.1.val : ℝ)) {(0, 1)} <
      condExpOn (fun _ ↦ 1) (fun x : Fin 2 × Fin 2 ↦ (x.1.val : ℝ)) {(1, 0)} :=
  ⟨report_monotone, report_not_preserves_join, report_condExp_reversal⟩
