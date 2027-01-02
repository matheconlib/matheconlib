/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.ObservationalATT
import Mathlib.Tactic.NormNum

/-!
# Finite observational ATT checks

The weight error is true odds minus candidate weight. The adjustment divides once by
the treated share. The two weighting conventions agree after changing the scale of the
weights. When controls disappear from the treated stratum, no function of the observed
law can recover the ATT for every value of the missing untreated outcome.
-/

set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.ObservationalATT MathEconLib.Probability MeasureTheory

example : att assigned 1 = 2 ∧ population.expect (response 1 true - response 1 false) = 4 :=
  treatment_effects

example : (∀ s, 0 < cellMass assigned true s → 0 < cellMass assigned false s) ∧
    cellMass assigned true 1 = 0 ∧ 0 < cellMass assigned false 1 :=
  one_sided_overlap

example (r w : Fin 2 → ℝ) :
    adjusted r w - att assigned 1 =
      (∑ s, cellMass assigned false s * (odds s - w s) * (regression s - r s)) /
        population.probEvent {i | assigned i = true} :=
  adjusted_sub_att r w

-- With neither correction the observed treated mean exceeds the ATT by one.
example : adjusted 0 0 - att assigned 1 = 1 := by
  rw [adjusted_sub_att]
  norm_num [odds_eq, regression, cellMass, assigned, stratum, population,
    Fin.sum_univ_succ, FinDist.probEvent_eq_sum_ite]

-- Odds weighting with a zero regression, wrong in the treated stratum.
example : (0 : Fin 2 → ℝ) 0 ≠ regression 0 ∧ adjusted 0 odds = 2 :=
  ⟨by norm_num [regression], weighting_conventions.1⟩

-- Standardization uses the correct regression even though the zero weight is wrong.
example : (0 : Fin 2 → ℝ) 0 ≠ odds 0 ∧ adjusted regression 0 = 2 := by
  refine ⟨?_, (att_eq_adjusted _ _ fun _ ↦ .inr rfl).symm.trans treatment_effects.1⟩
  rw [odds, (stratum_profile 0).2]
  norm_num

-- Correctness can switch between strata.
example : adjusted (fun s ↦ if s = 0 then 0 else regression s)
    (fun s ↦ if s = 0 then odds s else -1) = 2 := by
  refine (att_eq_adjusted _ _ ?_).symm.trans treatment_effects.1
  intro s
  by_cases h : s = 0 <;> simp [h]

example : odds 0 = 1 ∧ normalizedRatio 0 = 3 := by
  rw [normalizedRatio_eq, odds, (stratum_profile 0).2]
  norm_num

example : normalizedAdjusted 0 normalizedRatio = 2 ∧ adjusted 0 normalizedRatio = 0 :=
  weighting_conventions.2

example : cellMass separated true 0 = 1 / 2 ∧ cellMass separated false 0 = 0 :=
  missing_controls

example : observedLaw 1 = observedLaw 0 ∧ att separated 1 = 2 ∧ att separated 0 = 3 :=
  not_identified

example : ¬ ∃ f : Measure (Fin 2 × Bool × ℝ) → ℝ, ∀ a, f (observedLaw a) = att separated a := by
  rintro ⟨f, hf⟩
  have h := congrArg f (observedLaw_eq 1 0)
  rw [hf, hf, not_identified.2.1, not_identified.2.2] at h
  norm_num at h
