/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-point bounds for an approximate criterion

Criterion error at the candidate and reference points, together with their approximate
criterion comparison, bounds their exact criterion difference.
-/

public section

namespace MathEconLib.Examples.Econometrics

/-- Only the lower error bound at the candidate and the upper error bound at the reference
enter the excess criterion. The two errors can have different bounds. -/
theorem criterion_excess_le_of_two_point_error {Θ : Type*} {Q A : Θ → ℝ}
    {x xstar : Θ} {εx εstar τ : ℝ}
    (hx : -εx ≤ A x - Q x) (hstar : A xstar - Q xstar ≤ εstar)
    (hopt : A x ≤ A xstar + τ) : Q x ≤ Q xstar + (εx + εstar) + τ := by
  linarith

end MathEconLib.Examples.Econometrics
