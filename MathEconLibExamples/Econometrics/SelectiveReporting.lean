/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Selective reporting and comparisons of prevalence

In a population with no false positives the recorded fraction is prevalence times
the reporting probability among affected units. The bounds below are supplied by
the analyst. They need not coincide across populations. At zero prevalence the
reporting parameter is unrestricted within its interval.

A report means one binary indicator per unit, not a count of incidents or investigations.
See MathEconLib issue #1267 for the business victimization application.
-/

@[expose] public section

namespace MathEconLibExamples.Econometrics.SelectiveReporting

/-- A prevalence and some reporting probability reproduce the recorded fraction. -/
def Compatible (a b r p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q ∈ Set.Icc a b, r = p * q

variable {a b r p : ℝ}

/-- Every point of the interval can generate the observation, including zero. -/
theorem compatible_iff (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) :
    Compatible a b r p ↔ p ∈ Set.Icc (r / b) (min 1 (r / a)) := by
  have hb := ha.trans_le hab
  constructor
  · rintro ⟨⟨hp, hp'⟩, q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨(div_le_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hq' hp),
      le_min hp' ((le_div_iff₀ ha).mpr (mul_le_mul_of_nonneg_left hq hp))⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨hp', hu'⟩ := le_min_iff.mp hu
    have hp := (div_nonneg hr hb.le).trans hl
    refine ⟨⟨hp, hp'⟩, ?_⟩
    rcases hp.eq_or_lt with h | h
    · subst p
      have hz := (div_le_iff₀ hb).mp hl
      rw [zero_mul] at hz
      exact ⟨a, ⟨le_rfl, hab⟩, by rw [zero_mul, le_antisymm hz hr]⟩
    · refine ⟨r / p, ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩, ?_⟩
      · rw [mul_comm]
        exact (le_div_iff₀ ha).mp hu'
      · rw [mul_comm b]
        exact (div_le_iff₀ hb).mp hl
      · exact (mul_div_cancel₀ r h.ne').symm

/-- Both extremes are attainable when the observed rate does not exceed maximum reporting. -/
theorem endpoints (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) (hrb : r ≤ b) :
    Compatible a b r (r / b) ∧ Compatible a b r (min 1 (r / a)) := by
  have h : r / b ≤ min 1 (r / a) :=
    le_min ((div_le_one (ha.trans_le hab)).mpr hrb) (div_le_div_of_nonneg_left hr ha hab)
  exact ⟨(compatible_iff ha hab hr).mpr ⟨le_rfl, h⟩,
    (compatible_iff ha hab hr).mpr ⟨h, le_rfl⟩⟩

/-- Strict ranking for every compatible pair requires strict separation of the intervals.
The two reporting mechanisms may vary independently. -/
theorem robust_ranking_iff {c d s : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hs : 0 ≤ s) (hsd : s ≤ d) :
    (∀ p q, Compatible a b r p → Compatible c d s q → p < q) ↔
      min 1 (r / a) < s / d := by
  constructor
  · exact fun h => h _ _ (endpoints ha hab hr hrb).2 (endpoints hc hcd hs hsd).1
  · intro h p q hp hq
    exact lt_of_le_of_lt ((compatible_iff ha hab hr).mp hp).2
      (lt_of_lt_of_le h ((compatible_iff hc hcd hs).mp hq).1)

/-- Four percent recorded can hide more victimization than eight percent recorded. -/
theorem reporting_reversal :
    Compatible (1/10) 1 (4/100) (4/10) ∧ Compatible (1/10) 1 (8/100) (1/10) ∧
      (4/100 : ℝ) < 8/100 ∧ (1/10 : ℝ) < 4/10 := by
  norm_num [compatible_iff, Set.mem_Icc, min_def]

end MathEconLibExamples.Econometrics.SelectiveReporting
