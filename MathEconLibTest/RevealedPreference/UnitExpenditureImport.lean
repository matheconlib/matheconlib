/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.UnitExpenditure

/-!
# Independent unit-expenditure interface

The direct Hicksian bridge is available from its leaf module without the Slutsky
construction. Its full signature differentiates expenditure alone and identifies
the singleton demand on every nonnegative budget at positive income.
-/

assert_not_exists MathEconLib.RevealedPreference.exists_unitExpenditure_of_homothetic_slutsky
assert_not_exists MathEconLib.RevealedPreference.exists_utility_unique_bundle_demand_of_slutsky

open MathEconLib MathEconLib.RevealedPreference

example : ∀ {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ}
    {h : Bundle L → Bundle L},
    IsOpen P →
    (∀ p ∈ P, ∀ i, 0 < p i) →
    (∀ p ∈ P, 0 < e p) →
    (∀ p ∈ P, HasFDerivAt e (bundleCost (h p)) p) →
    (∀ p ∈ P, ∀ q ∈ P, e q ≤ dot q (h p)) →
    (∀ p ∈ P, dot p (h p) = e p) →
    (∀ p ∈ P, Nonnegative (h p)) →
    ∀ (p : P) (m : ℝ), 0 < m →
      Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
        {y | Nonnegative y ∧ dot p y ≤ m} = {(m / e p) • h p} :=
  @maximizers_unitExpenditureUtility_of_hicksian

-- The normalized-price interfaces use only derivatives along the simplex.
example : ∀ {L : ℕ} {p : Bundle L}, p ∈ normalizedPriceDomain L →
    ∀ {e : Bundle L → ℝ} {x y : Bundle L},
    (∀ i : Fin L, DifferentiableAt ℝ
      (fun t : ℝ ↦ e (p + t • (Pi.single i 1 - p))) 0) →
    (∀ q ∈ normalizedPriceDomain L, e q ≤ dot q x) → dot p x = e p →
    (∀ q ∈ normalizedPriceDomain L, e q ≤ dot q y) → dot p y = e p → y = x :=
  @eq_of_unitExpenditure_normalized

example : ∀ {L : ℕ} {e : Bundle L → ℝ} {b : Bundle L → Bundle L},
    (∀ p ∈ normalizedPriceDomain L, 0 < e p) →
    (∀ p ∈ normalizedPriceDomain L, ∀ i : Fin L, DifferentiableAt ℝ
      (fun t : ℝ ↦ e (p + t • (Pi.single i 1 - p))) 0) →
    (∀ p ∈ normalizedPriceDomain L, ∀ q ∈ normalizedPriceDomain L,
      e q ≤ e p * dot q (b p)) →
    (∀ p ∈ normalizedPriceDomain L, dot p (b p) = 1) →
    (∀ p ∈ normalizedPriceDomain L, Nonnegative (b p)) →
    ∀ (p : normalizedPriceDomain L) (m : ℝ), 0 < m →
      Choice.maximizers
        (Preferences.Preference.ofUtility (unitExpenditureUtility (normalizedPriceDomain L) e))
        {y | Nonnegative y ∧ dot p y ≤ m} = {m • b p} :=
  @maximizers_unitExpenditureUtility_normalized
