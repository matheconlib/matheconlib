/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Econometrics.Identification.DirectedEstimator
import Mathlib.Tactic.NormNum

/-! Regression tests for directed report bounds. -/

open MathEconLib.Identification

private def cap (p q : Bool) : ℝ := if p = q then 0 else 3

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
