/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Choice.BudgetExpenditure

/-! # Independent expenditure bounds for budget maximizers -/

assert_not_exists MathEconLib.RevealedPreference.Nonnegative

open MathEconLib MathEconLib.Preferences

variable {X : Type*} {R : Preference X} {c : X → ℝ} {m : ℝ} {x y : X}

example (hx : x ∈ Choice.maximizers R {z | c z ≤ m}) (hxy : R.lt x y) : m < c y :=
  Choice.income_lt_expenditure_of_lt hx hxy

variable [TopologicalSpace X]

example (hc : Continuous c) (hR : R.IsLocallyNonsatiated)
    (hx : x ∈ Choice.maximizers R {z | c z ≤ m}) (hxy : R.le x y) : m ≤ c y :=
  Choice.income_le_expenditure_of_le hc hR hx hxy

example (hc : Continuous c) (hR : R.IsLocallyNonsatiated)
    (hx : x ∈ Choice.maximizers R {z | c z ≤ m}) : c x = m :=
  Choice.expenditure_eq_income_of_mem_maximizers hc hR hx
