/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Demography.StablePopulation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A three-age stable population: stationary versus growing

Three age classes. Newborns survive to age one for sure and from age one to age two with
probability one half, so survivorship is `1, 1, 1/2`.

* With fertility `0, 1/2, 1` the net reproduction rate is one and the intrinsic growth factor is
  one.
* With fertility `0, 2, 8` the net reproduction rate is six and the intrinsic growth factor is two:
  at `x = 1/2` the Euler–Lotka sum is `2 · 1/4 + 8 · 1/2 · 1/8 = 1`. The stable age vector is
  `1, 1/2, 1/8`.

With workers aged one and retirees aged two, the stable old-age ratio is `1 / (2λ)`: one half in the
stationary population and one quarter in the growing one. A pay-as-you-go pension with contribution
rate one tenth therefore replaces one fifth of the wage in the stationary population and two fifths
in the growing one.
-/

@[expose] public section

namespace MathEconLib.Examples.Demography.StablePopulation

open MathEconLib.Demography Finset

/-- Survival probabilities: certain from age zero to one, one half from age one to two. -/
noncomputable def surv (a : ℕ) : ℝ := if a = 1 then 1 / 2 else 1

/-- Replacement-level fertility. -/
noncomputable def fertStationary (a : ℕ) : ℝ := if a = 1 then 1 / 2 else if a = 2 then 1 else 0

/-- Above-replacement fertility. -/
noncomputable def fertGrowing (a : ℕ) : ℝ := if a = 1 then 2 else if a = 2 then 8 else 0

theorem survivorship_surv_two : survivorship surv 2 = 1 / 2 := by
  norm_num [survivorship, surv]

theorem netReproduction_stationary : netReproduction 3 fertStationary surv = 1 := by
  norm_num [netReproduction, sum_range_succ, survivorship, surv, fertStationary]

theorem netReproduction_growing : netReproduction 3 fertGrowing surv = 6 := by
  norm_num [netReproduction, sum_range_succ, survivorship, surv, fertGrowing]

theorem lotkaSum_growing_half : lotkaSum 3 fertGrowing surv (2 : ℝ)⁻¹ = 1 := by
  norm_num [lotkaSum, sum_range_succ, survivorship, surv, fertGrowing]

theorem lotkaSum_stationary_one : lotkaSum 3 fertStationary surv (1 : ℝ)⁻¹ = 1 := by
  rw [inv_one, lotkaSum_one, netReproduction_stationary]

private theorem growing_nonneg : ∀ a ∈ range 3, 0 ≤ fertGrowing a * survivorship surv a := by
  intro a ha
  have : a < 3 := mem_range.mp ha
  interval_cases a <;> norm_num [survivorship, surv, fertGrowing]

private theorem growing_pos : ∃ a ∈ range 3, 0 < fertGrowing a * survivorship surv a :=
  ⟨1, by simp, by norm_num [survivorship, surv, fertGrowing]⟩

/-- The intrinsic growth factor of the growing population is two: it is the only positive root of
the Euler–Lotka equation. -/
theorem eq_two_of_lotkaSum_growing {lam : ℝ} (hlam : 0 < lam)
    (h : lotkaSum 3 fertGrowing surv lam⁻¹ = 1) : lam = 2 :=
  (existsUnique_lotkaSum_inv_eq_one growing_nonneg growing_pos).unique ⟨hlam, h⟩
    ⟨by norm_num, lotkaSum_growing_half⟩

theorem stableAgeVector_growing :
    stableAgeVector surv 2 0 = 1 ∧ stableAgeVector surv 2 1 = 1 / 2 ∧
      stableAgeVector surv 2 2 = 1 / 8 := by
  norm_num [stableAgeVector, survivorship, surv]

theorem isBalancedGrowth_growing :
    IsBalancedGrowth 3 fertGrowing surv 2 (stableAgeVector surv 2) :=
  (isBalancedGrowth_stableAgeVector_iff (by norm_num) _ _ (by norm_num)).mpr
    lotkaSum_growing_half

theorem ageRatio_stationary : ageRatio {2} {1} (survivorship surv) 1 = 1 / 2 := by
  norm_num [ageRatio, groupWeight, survivorship, surv]

theorem ageRatio_growing : ageRatio {2} {1} (survivorship surv) 2 = 1 / 4 := by
  norm_num [ageRatio, groupWeight, survivorship, surv]

theorem replacementRate_stationary :
    replacementRate (1 / 10) (ageRatio {2} {1} (survivorship surv) 1) = 1 / 5 := by
  rw [ageRatio_stationary]; norm_num [replacementRate]

theorem replacementRate_growing :
    replacementRate (1 / 10) (ageRatio {2} {1} (survivorship surv) 2) = 2 / 5 := by
  rw [ageRatio_growing]; norm_num [replacementRate]

/-- The library theorem predicts the comparison: the old-age ratio falls from one half to one
quarter as the growth factor rises from one to two. -/
theorem ageRatio_growing_lt_stationary :
    ageRatio {2} {1} (survivorship surv) 2 < ageRatio {2} {1} (survivorship surv) 1 :=
  ageRatio_strictAntiOn (by simp) (by simp)
    (by intro a ha; rw [mem_singleton] at ha; subst ha; norm_num [survivorship, surv])
    (by intro b hb; rw [mem_singleton] at hb; subst hb; norm_num [survivorship, surv])
    (by intro a ha b hb; rw [mem_singleton] at ha hb; omega)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)

end MathEconLib.Examples.Demography.StablePopulation
