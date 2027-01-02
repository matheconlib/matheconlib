/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # The support criterion through the public import -/

open MathEconLib.Probability

example {α E : Type*} [Fintype α] [NormedAddCommGroup E] (d : FinDist α) (f g : α → E) :
    d.expect (fun a ↦ ‖f a - g a‖ ^ 2) = 0 ↔ ∀ a ∈ d.support, f a = g a :=
  d.expect_norm_sub_sq_eq_zero_iff f g
