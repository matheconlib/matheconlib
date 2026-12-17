/-
Copyright (c) 2026 Bo Cowgill, Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Order.StrongSetOrder
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Basic.Real.Basic

import MathEconLib.ForMathlib.FourFunctions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Ring

/-! # Weighted sums on strongly ordered finite events

The Ahlswede–Daykin four-functions theorem compares weighted sums on finite
events in a distributive lattice. A common shift of a monotone payoff removes
the nonnegativity restriction without requiring either event to have positive
mass. This extracts the finite comparison from
`MathEconLib.Auction.Affiliation.FiniteCondExp` (PR #27, Bo Cowgill).
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace MathEconLib

variable {α : Type*} [DistribLattice α]

private theorem sum_mul_sum_le_of_strongSetLE_of_nonneg
    {f g : α → ℝ} {A B : Finset α}
    (horder : StrongSetLE (A : Set α) (B : Set α))
    (hf : ∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x)
    (hg : MonotoneOn g ((A : Set α) ∪ (B : Set α))) (hg0 : ∀ x, x ∈ A ∨ x ∈ B → 0 ≤ g x)
    (hmul : ∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) :
    (∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤
      (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x) := by
  classical
  let FA : α → ℝ := fun x ↦ if x ∈ A then f x else 0
  let FB : α → ℝ := fun x ↦ if x ∈ B then f x else 0
  let G : α → ℝ := fun x ↦ if x ∈ A ∪ B then g x else 0
  let GA : α → ℝ := fun x ↦ G x * FA x
  let GB : α → ℝ := fun x ↦ G x * FB x
  have hFA : ∀ x, 0 ≤ FA x := by
    intro x
    by_cases hx : x ∈ A
    · simpa [FA, hx] using hf x (Or.inl hx)
    · simp [FA, hx]
  have hFB : ∀ x, 0 ≤ FB x := by
    intro x
    by_cases hx : x ∈ B
    · simpa [FB, hx] using hf x (Or.inr hx)
    · simp [FB, hx]
  have hG : ∀ x, 0 ≤ G x := by
    intro x
    by_cases hx : x ∈ A ∪ B
    · simpa only [G, ite_eq_left hx] using hg0 x (mem_union.mp hx)
    · simp only [G, ite_eq_right hx, le_refl]
  have hGA : ∀ x, 0 ≤ GA x := fun x ↦ mul_nonneg (hG x) (hFA x)
  have hGB : ∀ x, 0 ≤ GB x := fun x ↦ mul_nonneg (hG x) (hFB x)
  have hweight : FourFunctionsLE FA FB FA FB := by
    intro a b
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ B
      · have hi : a ⊓ b ∈ A := horder.inf_mem ha hb
        have hs : a ⊔ b ∈ B := horder.sup_mem ha hb
        simpa only [FA, FB, ite_eq_left ha, ite_eq_left hb, ite_eq_left hi, ite_eq_left hs] using
          hmul a ha b hb
      · simpa [FB, hb] using mul_nonneg (hFA (a ⊓ b)) (hFB (a ⊔ b))
    · simpa [FA, ha] using mul_nonneg (hFA (a ⊓ b)) (hFB (a ⊔ b))
  have hfour : FourFunctionsLE GA FB FA GB := by
    refine hweight.mul_left_mul_sup hFA hFB hG ?_
    intro a b hab
    have ha : a ∈ A := by
      by_contra hn
      simp [FA, hn] at hab
    have hb : b ∈ B := by
      by_contra hn
      simp [FB, hn] at hab
    have hs : a ⊔ b ∈ B := horder.sup_mem ha hb
    have ha' : a ∈ A ∪ B := mem_union.mpr (Or.inl ha)
    have hs' : a ⊔ b ∈ A ∪ B := mem_union.mpr (Or.inr hs)
    simpa only [G, ite_eq_left ha', ite_eq_left hs'] using hg (Or.inl ha) (Or.inr hs) le_sup_left
  have h := four_functions_theorem GA FB FA GB
    (Pi.le_def.mpr hGA) (Pi.le_def.mpr hFB) (Pi.le_def.mpr hFA) (Pi.le_def.mpr hGB)
    hfour A B
  have hi : A ⊼ B ⊆ A := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_infs.mp hz
    exact horder.inf_mem ha hb
  have hs : A ⊻ B ⊆ B := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sups.mp hz
    exact horder.sup_mem ha hb
  have hle : (∑ x ∈ A ⊼ B, FA x) * (∑ x ∈ A ⊻ B, GB x) ≤
      (∑ x ∈ A, FA x) * (∑ x ∈ B, GB x) :=
    mul_le_mul (sum_le_sum_of_subset_of_nonneg hi fun x _ _ ↦ hFA x)
      (sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ hGB x)
      (sum_nonneg fun x _ ↦ hGB x) (sum_nonneg fun x _ ↦ hFA x)
  have hGAeq : ∑ x ∈ A, GA x = ∑ x ∈ A, g x * f x :=
    sum_congr rfl fun x hx ↦ by simp [GA, G, FA, mem_union, hx]
  have hFBeq : ∑ x ∈ B, FB x = ∑ x ∈ B, f x :=
    sum_congr rfl fun x hx ↦ by simp [FB, hx]
  have hFAeq : ∑ x ∈ A, FA x = ∑ x ∈ A, f x :=
    sum_congr rfl fun x hx ↦ by simp [FA, hx]
  have hGBeq : ∑ x ∈ B, GB x = ∑ x ∈ B, g x * f x :=
    sum_congr rfl fun x hx ↦ by simp [GB, G, FB, mem_union, hx]
  have h' := h.trans hle
  rw [hGAeq, hFBeq, hFAeq, hGBeq, mul_comm (∑ x ∈ A, f x)] at h'
  exact h'

/-- A signed monotone payoff has weakly ordered cross-multiplied weighted sums
on strongly ordered finite events, under the mixed-pair weight inequality.
The payoff need only be monotone on the union of the events, and weights need
only be nonnegative there; empty events are allowed.
No normalization or common finite ambient sublattice is required. -/
theorem sum_mul_sum_le_of_strongSetLE
    {f g : α → ℝ} {A B : Finset α}
    (horder : StrongSetLE (A : Set α) (B : Set α))
    (hf : ∀ x, x ∈ A ∨ x ∈ B → 0 ≤ f x)
    (hg : MonotoneOn g ((A : Set α) ∪ (B : Set α)))
    (hmul : ∀ a ∈ A, ∀ b ∈ B, f a * f b ≤ f (a ⊓ b) * f (a ⊔ b)) :
    (∑ x ∈ A, g x * f x) * (∑ x ∈ B, f x) ≤
      (∑ x ∈ B, g x * f x) * (∑ x ∈ A, f x) := by
  classical
  by_cases hA : A = ∅
  · subst A
    simp
  have hU : (A ∪ B).Nonempty := by
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
  obtain ⟨m, _, hm⟩ := (A ∪ B).exists_min_image g hU
  let c : ℝ := -g m
  have hc : ∀ x, x ∈ A ∨ x ∈ B → 0 ≤ g x + c := by
    intro x hx
    change 0 ≤ g x + -g m
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (hm x (Finset.mem_union.mpr hx))
  have hgc : MonotoneOn (fun x ↦ g x + c) ((A : Set α) ∪ (B : Set α)) := by
    intro x hx y hy hxy
    exact add_le_add_left (hg hx hy hxy) c
  have h := sum_mul_sum_le_of_strongSetLE_of_nonneg horder hf hgc hc hmul
  have hshift (E : Finset α) :
      ∑ x ∈ E, (g x + c) * f x = (∑ x ∈ E, g x * f x) + c * ∑ x ∈ E, f x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hshift A, hshift B] at h
  apply (add_le_add_iff_right (c * (∑ x ∈ A, f x) * (∑ x ∈ B, f x))).mp
  calc
    _ = ((∑ x ∈ A, g x * f x) + c * ∑ x ∈ A, f x) * (∑ x ∈ B, f x) := by ring
    _ ≤ ((∑ x ∈ B, g x * f x) + c * ∑ x ∈ B, f x) * (∑ x ∈ A, f x) := h
    _ = _ := by ring

end MathEconLib

end
