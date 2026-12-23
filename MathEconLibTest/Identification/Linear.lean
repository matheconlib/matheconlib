/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Identification.Linear

/-! # The linear identification criterion through its public import -/

-- This module contains only a signature test.
set_option linter.privateModule false

open MathEconLib.Identification

variable {R B Y V : Type*} [Semiring R] [AddCommGroup B] [Module R B]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid V] [Module R V]

example (A : B →ₗ[R] Y) (L : B →ₗ[R] V) (p : Y) (hs : ∃ x, A x = p) :
    IsPointIdentified Set.univ A L p ↔ A.ker ≤ L.ker :=
  isPointIdentified_linear_iff A L p hs
