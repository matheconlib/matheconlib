/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Finite total variation and overlap through the public import
-/

set_option linter.privateModule false

open MathEconLib.Probability

variable {α : Type*} [Fintype α]

example (p q : FinDist α) :
    p.tv q = 1 - ∑ x, min (p.pmf x) (q.pmf x) :=
  p.tv_eq_one_sub_overlap q

/-- A law shares all of its mass with itself. -/
example (p : FinDist α) : p.tv p = 0 := by
  rw [p.tv_eq_one_sub_overlap p]
  simp only [min_self, p.sum_one, sub_self]
