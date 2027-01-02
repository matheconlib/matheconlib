/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Public cross-moment bounds and the degenerate equality case -/

open MathEconLib.Probability

variable {J : Type*} [Fintype J] (d : FinDist J)

example (r f g : J → ℝ) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (h : ∀ j, r j ^ 2 ≤ f j * g j) :
    d.expect r ^ 2 ≤ d.expect f * d.expect g :=
  d.expect_sq_le_expect_mul_expect r f g hf hg h

example (p y : J → ℝ) :
    (d.expect (fun j ↦ p j * y j)) ^ 2 ≤
      d.expect (fun j ↦ p j ^ 2) * d.expect (fun j ↦ y j ^ 2) :=
  d.expect_mul_sq_le p y

example (p y : J → ℝ) :
    (d.expect (fun j ↦ p j * y j)) ^ 2 =
      d.expect (fun j ↦ p j ^ 2) * d.expect (fun j ↦ y j ^ 2) ↔
      (∀ j, 0 < d.pmf j → p j = 0) ∨ ∃ t : ℝ, ∀ j, 0 < d.pmf j → y j = t * p j :=
  d.expect_mul_sq_eq_iff p y

example (y : J → ℝ) :
    (d.expect (fun j ↦ (0 : ℝ) * y j)) ^ 2 =
      d.expect (fun _ ↦ (0 : ℝ) ^ 2) * d.expect (fun j ↦ y j ^ 2) :=
  (d.expect_mul_sq_eq_iff (fun _ ↦ 0) y).mpr (.inl fun _ _ ↦ rfl)
