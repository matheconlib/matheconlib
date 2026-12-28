/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Public-import signature tests for capped resource prices. -/

open MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R] {A : Matrix R I ℝ}
  {b p : R → ℝ} {c x u : I → ℝ}

example (hx : Feasible A b x) (hp : Covers A c p)
    (h : dotProduct b p ≤ dotProduct c x) :
    (∀ r, p r * (b r - A.mulVec x r) = 0) ∧
    (∀ i, x i * (A.transpose.mulVec p i - c i) = 0) :=
  tight_at_equality hx hp h

example (hx : Feasible A b x) (hu : x ≤ u)
    (hm : ∀ y, Feasible A b y → y ≤ u → dotProduct c y ≤ dotProduct c x) :
    ∃ p : R → ℝ, 0 ≤ p ∧ (∀ r, p r * (b r - A.mulVec x r) = 0) ∧
      ∀ i, (x i < u i → c i ≤ A.transpose.mulVec p i) ∧
        (0 < x i → A.transpose.mulVec p i ≤ c i) :=
  box_prices hx hu hm
