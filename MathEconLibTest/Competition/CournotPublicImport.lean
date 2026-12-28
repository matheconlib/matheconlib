/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Pin of the one-date Cournot profit identity through the umbrella import. -/

open MathEconLib.Competition.Cournot

example {n : ℕ} (a b k : ℝ) (i : Fin n) (q : Fin n → ℝ) (x : ℝ) :
    profit a b k i (Function.update q i x) - profit a b k i q =
      (x - q i) * (a - b * ∑ j, q j - k - b * x) :=
  profit_update_sub a b k i q x

#print axioms profit_update_sub
