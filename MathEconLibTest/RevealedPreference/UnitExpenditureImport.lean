/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.UnitExpenditure

/-!
# Independent unit-expenditure interface

The unit-expenditure interface covers the least cost of reaching utility one and the
full set of utility maximizers at positive income. Price differentiability gives the
singleton Hicksian bridge.
-/

assert_not_exists MathEconLib.RevealedPreference.exists_unitExpenditure_of_homothetic_slutsky
assert_not_exists MathEconLib.RevealedPreference.exists_utility_unique_bundle_demand_of_slutsky

open MathEconLib MathEconLib.RevealedPreference

example {L : ℕ} (P : Set (Bundle L)) (e : Bundle L → ℝ) (p y : Bundle L) :
    y ∈ unitExpenditureSupports P e p ↔ Nonnegative y ∧ (∀ q ∈ P, e q ≤ dot q y) ∧
      dot p y = e p :=
  Iff.rfl

example : ∀ {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ},
    (∀ q ∈ P, Nonnegative q) → (∀ q ∈ P, 0 < e q) → P.Nonempty →
    ∀ {y : Bundle L}, Nonnegative y → ∀ {t : ℝ},
      t ≤ unitExpenditureUtility P e y ↔ ∀ q ∈ P, t * e q ≤ dot q y :=
  @le_unitExpenditureUtility_iff

example : ∀ {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ},
    (∀ q ∈ P, Nonnegative q) → (∀ q ∈ P, 0 < e q) →
    ∀ {p : Bundle L}, p ∈ P → (unitExpenditureSupports P e p).Nonempty →
      IsLeast (dot p '' {y | Nonnegative y ∧ 1 ≤ unitExpenditureUtility P e y}) (e p) :=
  @isLeast_unitExpenditureUtility

example : ∀ {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ},
    (∀ q ∈ P, Nonnegative q) → (∀ q ∈ P, 0 < e q) →
    ∀ {p : Bundle L}, p ∈ P → (unitExpenditureSupports P e p).Nonempty →
      ∀ {m : ℝ}, 0 < m →
        Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
          (nonnegativeBudget p m) = (fun y ↦ (m / e p) • y) '' unitExpenditureSupports P e p :=
  @maximizers_unitExpenditureUtility_eq_image_supports

example : ∀ {L : ℕ} {P : Set (Bundle L)} {e : Bundle L → ℝ},
    IsOpen P → (∀ q ∈ P, Nonnegative q) → (∀ q ∈ P, 0 < e q) →
    ∀ {p h : Bundle L}, p ∈ P → HasFDerivAt e (bundleCost h) p →
      h ∈ unitExpenditureSupports P e p → ∀ {m : ℝ}, 0 < m →
        Choice.maximizers (Preferences.Preference.ofUtility (unitExpenditureUtility P e))
          (nonnegativeBudget p m) = {(m / e p) • h} :=
  @maximizers_unitExpenditureUtility_of_hicksian_at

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
