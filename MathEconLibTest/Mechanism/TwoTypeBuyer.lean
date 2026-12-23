/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Two-type buyer for the Rochet payment regressions
-/

@[expose] public section

namespace MathEconLibTest.Mechanism.TwoTypeBuyer

/-- A purchase is worth `2` to the high type `true` and `0` to the low type `false`.
No purchase is worth `0`. -/
def value (t buy : Bool) : ℝ := if buy then (if t then 2 else 0) else 0

/-- Buy exactly at the high type. -/
def buyIfHigh (t : Bool) : Bool := t

end MathEconLibTest.Mechanism.TwoTypeBuyer
