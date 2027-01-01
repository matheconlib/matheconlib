/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Econometrics.Identification.DirectedEstimator
import Mathlib.Tactic.NormNum

/-! Regression tests for directed report bounds. -/

-- This test module exports no declarations.
set_option linter.privateModule false

open MathEconLib.Identification

private def cap (p q : Bool) : ℝ := if q ∧ ¬ p then 3 else 0

private def target (p : Bool) : ℝ := if p then 9 else 2

private theorem cap_triangle (p q r : Bool) : cap p r ≤ cap p q + cap q r := by
  cases p <;> cases q <;> cases r <;> norm_num [cap]

-- The sharp common error is 2, including the endpoint.
example (B : ℝ) :
    (∃ f : Bool → ℝ, (∀ p q, f q - f p ≤ cap p q) ∧
      ∀ x ∈ (Set.univ : Set Bool), |f x - target x| ≤ B) ↔ 2 ≤ B := by
  refine (exists_directed_estimator_iff (M := Set.univ) (O := id) (T := target)
    (fun p ↦ by simp [cap]) cap_triangle (fun _ ↦ B)).trans ?_
  constructor
  · intro h
    have h' := h false (Set.mem_univ _) true (Set.mem_univ _)
    norm_num [target, cap] at h'
    linarith
  · intro h x _ y _
    cases x <;> cases y <;> norm_num [target, cap] <;> linarith

-- Empty admissible sets impose no tolerance restrictions.
example (B : ℝ) :
    ∃ f : Bool → ℝ, (∀ p q, f q - f p ≤ cap p q) ∧
      ∀ x ∈ (∅ : Set Bool), |f x - target x| ≤ B := by
  apply (exists_directed_estimator_iff_identifiedSet (M := ∅) (O := id) (T := target)
    (fun p ↦ by simp [cap]) cap_triangle B).mpr
  simp [identifiedSet]

-- A report evaluated at estimated moments incurs at most the extra Lipschitz error.
example {α β : Type*} (M : Set α) (O : α → β) (T : α → ℝ) (d : β → β → ℝ)
    (B L : ℝ) (hL : 0 ≤ L) (hd : ∀ p, d p p = 0)
    (ht : ∀ p q r, d p r ≤ d p q + d q r) (hs : ∀ p q, d p q = d q p)
    (h : ∀ x ∈ M, ∀ y ∈ M, T y - T x ≤ B + L * d (O x) (O y) + B) :
    ∃ f : β → ℝ, ∀ x ∈ M, ∀ q, |f q - T x| ≤ B + L * d (O x) q := by
  have hc (p q r : β) : L * d p r ≤ L * d p q + L * d q r := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ht p q r) hL
  obtain ⟨f, hf, he⟩ := (exists_directed_estimator_iff (M := M) (T := T) (O := O)
    (c := fun p q ↦ L * d p q) (fun p ↦ by simp [hd]) hc (fun _ ↦ B)).mpr h
  refine ⟨f, fun x hx q ↦ abs_le.mpr ?_⟩
  have hq := hf q (O x)
  rw [hs q (O x)] at hq
  constructor <;> linarith [(abs_le.mp (he x hx)).1, (abs_le.mp (he x hx)).2, hf (O x) q]
