/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference

/-!
# Public homothetic integrability interface

Import only the topic umbrella and pin the complete Slutsky rationalization
contract: one utility uniquely rationalizes all positive-income demands on
nonnegative budgets, with no supplied expenditure or nonempty-domain premise.
-/

open MathEconLib MathEconLib.RevealedPreference

example : ∀ {L : ℕ} {P : Set (Bundle L)} {b : Bundle L → Bundle L},
    Convex ℝ P → IsOpen P →
    (∀ p ∈ P, ∀ i, 0 < p i) →
    DifferentiableOn ℝ b P →
    (∀ p ∈ P, ∀ v w, dot w (fderiv ℝ b p v) = dot v (fderiv ℝ b p w)) →
    (∀ p ∈ P, ∀ v, dot v (fderiv ℝ b p v) + (dot v (b p)) ^ 2 ≤ 0) →
    (∀ p ∈ P, dot p (b p) = 1) →
    (∀ p ∈ P, Nonnegative (b p)) →
    ∃ U : Utility L, ∀ (p : P) (m : ℝ), 0 < m →
      Choice.maximizers (Preferences.Preference.ofUtility U)
        {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} :=
  @exists_utility_unique_bundle_demand_of_slutsky
