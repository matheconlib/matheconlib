/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Choice.ExpenditureDuality

/-! # Independent fixed-utility expenditure interface -/

assert_not_exists MathEconLib.RevealedPreference.nonnegativeBudget

open MathEconLib MathEconLib.Preferences

example {X : Type*} (C : Set X) (k U : X → ℝ) {a m : ℝ}
    (hmin : IsLeast (k '' {x | x ∈ C ∧ a ≤ U x}) m)
    (hstrict : ∀ x ∈ C, a < U x → m < k x) :
    Choice.maximizers (Preference.ofUtility U) {x | x ∈ C ∧ k x ≤ m} =
      {x | x ∈ C ∧ a ≤ U x ∧ IsMinOn k {z | z ∈ C ∧ a ≤ U z} x} :=
  Choice.maximizers_eq_expenditureMinimizers C k U hmin hstrict
