/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.RevealedPreference.Basic

/-! # Shared nonnegative income budgets -/

assert_not_exists MathEconLib.RevealedPreference.unitExpenditureUtility

open MathEconLib.RevealedPreference

example {L : ℕ} (p : Bundle L) (m : ℝ) (x : Bundle L) :
    x ∈ nonnegativeBudget p m ↔ Nonnegative x ∧ dot p x ≤ m :=
  mem_nonnegativeBudget p m x

example {L : ℕ} (p : Bundle L) (m : ℝ) : IsClosed (nonnegativeBudget p m) :=
  isClosed_nonnegativeBudget p m

example {L : ℕ} (p : Bundle L) (m : ℝ) : Convex ℝ (nonnegativeBudget p m) :=
  convex_nonnegativeBudget p m
