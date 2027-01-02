/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pay-as-you-go pensions: the Aaron condition and the zero-sum transition

Two-period lives. A worker of cohort `t` earns `w` when young and retires in the next period. The
number of workers grows by the factor `G` per period and the wage by the factor `Γ`; the gross
interest factor is `R > 0`. A pay-as-you-go (PAYG) system taxes each worker `τ * w` and pays the
proceeds to the current retirees, so each retiree receives `τ * G * Γ * w`, the contributions of
`G` workers whose wages have grown by `Γ`. A funded system invests the same contribution and pays
`τ * w * R`.

* **Aaron condition.** PAYG raises a cohort's lifetime wealth, relative to no system or to a funded
  system, exactly when `R < G * Γ`. It leaves lifetime wealth unchanged exactly when `G * Γ = R`.
* **Budget sets.** With positive wage and contribution rate, the lifetime budget set with PAYG
  contains the budget set without it iff `R ≤ G * Γ`, and contains it strictly iff `R < G * Γ`.
* **Zero-sum transition.** Let `C₀ * g ^ t` be the wage bill of cohort `t`, with `g = G * Γ`. The
  first retirees receive `τ * C₀` for nothing. Cohort `t`'s aggregate gain, discounted to date zero,
  telescopes, so the present value of the gains of the first retirees and the next `T` cohorts is
  `τ * C₀ * (g / R) ^ T`. When `0 ≤ g < R` this tends to zero: the working cohorts' losses add up,
  in present value, to exactly the first retirees' windfall.

All statements are partial equilibrium: `R`, `G` and `Γ` are given. They do not claim that PAYG is
or is not Pareto improving in a general-equilibrium overlapping-generations economy.

## References

Paul A. Samuelson (1958), *An Exact Consumption-Loan Model of Interest with or without the Social
Contrivance of Money*, *Journal of Political Economy* **66**(6), 467–482.
[DOI: 10.1086/258100](https://doi.org/10.1086/258100).

Henry Aaron (1966), *The Social Insurance Paradox*, *Canadian Journal of Economics and Political
Science* **32**(3), 371–374. [DOI: 10.2307/139995](https://doi.org/10.2307/139995).

Hans-Werner Sinn (2000), *Why a Funded Pension System is Needed and Why It is Not Needed*,
*International Tax and Public Finance* **7**(4), 389–410, Section 5, Propositions 1–2.
[DOI: 10.1023/A:1008760717038](https://doi.org/10.1023/A:1008760717038).
The zero-sum identity is stated here for a constant growth factor.
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.PayAsYouGo

open Finset Filter Topology

/-- Lifetime wealth, in units of first-period consumption, of a worker with wage `w` under a PAYG
system with contribution rate `τ`, population growth `G`, wage growth `Γ` and interest factor
`R`. -/
noncomputable def lifetimeWealthPayg (τ G Γ R w : ℝ) : ℝ :=
  w * (1 - τ) + τ * G * Γ * w / R

/-- Lifetime wealth of the same worker under a funded system with the same contribution. -/
noncomputable def lifetimeWealthFunded (τ R w : ℝ) : ℝ :=
  w * (1 - τ) + τ * w * R / R

/-- The lifetime wealth gain from PAYG relative to no system. -/
noncomputable def paygGain (τ G Γ R w : ℝ) : ℝ :=
  τ * w * (G * Γ / R - 1)

/-- A funded system is wealth-neutral. -/
theorem lifetimeWealthFunded_eq {τ R : ℝ} (w : ℝ) (hR : R ≠ 0) :
    lifetimeWealthFunded τ R w = w := by
  unfold lifetimeWealthFunded
  field_simp
  ring

theorem lifetimeWealthPayg_eq (τ G Γ w : ℝ) {R : ℝ} (hR : R ≠ 0) :
    lifetimeWealthPayg τ G Γ R w = w + paygGain τ G Γ R w := by
  unfold lifetimeWealthPayg paygGain
  field_simp
  ring

private theorem paygGain_pos_iff' {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) :
    0 < paygGain τ G Γ R w ↔ 1 < G * Γ / R := by
  unfold paygGain
  rw [mul_pos_iff_of_pos_left (mul_pos hτ hw), sub_pos]

/-- **Aaron condition.** PAYG raises lifetime wealth iff population growth times wage growth
exceeds the interest factor. -/
theorem paygGain_pos_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    0 < paygGain τ G Γ R w ↔ R < G * Γ := by
  rw [paygGain_pos_iff' hτ hw, one_lt_div hR]

/-- PAYG leaves lifetime wealth unchanged iff population growth times wage growth equals the
interest factor. -/
theorem paygGain_eq_zero_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    paygGain τ G Γ R w = 0 ↔ G * Γ = R := by
  unfold paygGain
  rw [mul_eq_zero, sub_eq_zero, div_eq_one_iff_eq hR.ne']
  constructor
  · rintro (h | h)
    · exact absurd h (mul_pos hτ hw).ne'
    · exact h
  · exact Or.inr

/-- PAYG lowers lifetime wealth iff population growth times wage growth falls short of the
interest factor. -/
theorem paygGain_neg_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    paygGain τ G Γ R w < 0 ↔ G * Γ < R := by
  unfold paygGain
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (mul_pos hτ hw), neg_pos, sub_neg,
    div_lt_one hR]

/-- PAYG beats a funded system with the same contribution iff `R < G * Γ`. -/
theorem lifetimeWealthFunded_lt_payg_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w)
    (hR : 0 < R) :
    lifetimeWealthFunded τ R w < lifetimeWealthPayg τ G Γ R w ↔ R < G * Γ := by
  rw [lifetimeWealthFunded_eq w hR.ne', lifetimeWealthPayg_eq τ G Γ w hR.ne',
    lt_add_iff_pos_right, paygGain_pos_iff hτ hw hR]

/-- The lifetime budget set: nonnegative consumption whose present value is at most `I`. -/
def budgetSet (R I : ℝ) : Set (ℝ × ℝ) :=
  {c | 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c.1 + c.2 / R ≤ I}

theorem budgetSet_subset_budgetSet_iff {R I J : ℝ} (hI : 0 ≤ I) :
    budgetSet R I ⊆ budgetSet R J ↔ I ≤ J := by
  constructor
  · intro h
    have := (h (show (I, (0 : ℝ)) ∈ budgetSet R I by simp [budgetSet, hI])).2.2
    simpa using this
  · rintro hIJ c ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3.trans hIJ⟩

theorem budgetSet_ssubset_budgetSet_iff {R I J : ℝ} (hI : 0 ≤ I) :
    budgetSet R I ⊂ budgetSet R J ↔ I < J := by
  rw [Set.ssubset_iff_subset_ne, budgetSet_subset_budgetSet_iff hI]
  constructor
  · rintro ⟨hle, hne⟩
    refine lt_of_le_of_ne hle fun h => hne ?_
    rw [h]
  · intro hlt
    refine ⟨hlt.le, fun h => ?_⟩
    have hJ : (J, (0 : ℝ)) ∈ budgetSet R J := by simp [budgetSet, (hI.trans hlt.le)]
    rw [← h] at hJ
    have := hJ.2.2
    simp at this
    linarith

/-- With PAYG, the lifetime budget set contains the budget set without it iff `R ≤ G * Γ`. -/
theorem budgetSet_subset_payg_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    budgetSet R w ⊆ budgetSet R (lifetimeWealthPayg τ G Γ R w) ↔ R ≤ G * Γ := by
  rw [budgetSet_subset_budgetSet_iff hw.le, lifetimeWealthPayg_eq τ G Γ w hR.ne',
    le_add_iff_nonneg_right, ← not_lt, paygGain_neg_iff hτ hw hR, not_lt]

/-- With PAYG, the lifetime budget set strictly contains the budget set without it iff
`R < G * Γ`. -/
theorem budgetSet_ssubset_payg_iff {τ G Γ R w : ℝ} (hτ : 0 < τ) (hw : 0 < w) (hR : 0 < R) :
    budgetSet R w ⊂ budgetSet R (lifetimeWealthPayg τ G Γ R w) ↔ R < G * Γ := by
  rw [budgetSet_ssubset_budgetSet_iff hw.le, lifetimeWealthPayg_eq τ G Γ w hR.ne',
    lt_add_iff_pos_right, paygGain_pos_iff hτ hw hR]

/-- Cohort `t`'s aggregate PAYG gain, discounted to date zero, when the wage bill of cohort `t` is
`C₀ * g ^ t` with `g = G * Γ`: `τ * C₀ * g ^ t * (g / R - 1)` in date-`t` units. -/
noncomputable def cohortGain (τ C₀ g R : ℝ) (t : ℕ) : ℝ :=
  R⁻¹ ^ t * (τ * (C₀ * g ^ t) * (g / R - 1))

/-- Each cohort's discounted gain is a difference of consecutive discounted contributions. -/
theorem cohortGain_eq (τ C₀ g : ℝ) {R : ℝ} (hR : R ≠ 0) (t : ℕ) :
    cohortGain τ C₀ g R t =
      τ * (R⁻¹ ^ (t + 1) * (C₀ * g ^ (t + 1)) - R⁻¹ ^ t * (C₀ * g ^ t)) := by
  unfold cohortGain
  rw [pow_succ, pow_succ]
  field_simp

/-- The discounted gains of the first `T` working cohorts telescope. -/
theorem sum_cohortGain (τ C₀ g : ℝ) {R : ℝ} (hR : R ≠ 0) (T : ℕ) :
    ∑ t ∈ range T, cohortGain τ C₀ g R t = τ * C₀ * (g / R) ^ T - τ * C₀ := by
  simp_rw [cohortGain_eq τ C₀ g hR, ← mul_sum,
    sum_range_sub (fun t => R⁻¹ ^ t * (C₀ * g ^ t)) T, div_eq_mul_inv, mul_pow]
  ring

/-- The present value of the gains of the first retirees, who receive `τ * C₀` for nothing, and
of the next `T` cohorts. -/
theorem presentValue_gains (τ C₀ g : ℝ) {R : ℝ} (hR : R ≠ 0) (T : ℕ) :
    τ * C₀ + ∑ t ∈ range T, cohortGain τ C₀ g R t = τ * C₀ * (g / R) ^ T := by
  rw [sum_cohortGain τ C₀ g hR]
  ring

/-- **Zero-sum transition.** If `0 ≤ g < R`, the discounted gains of all working cohorts sum to
minus the first retirees' windfall `τ * C₀`. -/
theorem tendsto_sum_cohortGain (τ C₀ : ℝ) {g R : ℝ} (hR : 0 < R) (hg : 0 ≤ g) (hgR : g < R) :
    Tendsto (fun T => ∑ t ∈ range T, cohortGain τ C₀ g R t) atTop (𝓝 (-(τ * C₀))) := by
  have hlim : Tendsto (fun T : ℕ => (g / R) ^ T) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hg hR.le) ((div_lt_one hR).mpr hgR)
  have h := (hlim.const_mul (τ * C₀)).sub_const (τ * C₀)
  rw [mul_zero, zero_sub] at h
  refine h.congr fun T => ?_
  rw [sum_cohortGain τ C₀ g hR.ne']

/-- The present value of all PAYG gains, the first retirees included, tends to zero when
`0 ≤ g < R`. -/
theorem tendsto_presentValue_gains (τ C₀ : ℝ) {g R : ℝ} (hR : 0 < R) (hg : 0 ≤ g)
    (hgR : g < R) :
    Tendsto (fun T => τ * C₀ + ∑ t ∈ range T, cohortGain τ C₀ g R t) atTop (𝓝 0) := by
  have h := (tendsto_sum_cohortGain τ C₀ hR hg hgR).const_add (τ * C₀)
  rwa [add_neg_cancel] at h

/-- A worked example with shrinking population: `G = 99/100`, `Γ = 101/100`, `R = 21/20`. A 10
percent contribution costs a worker with wage 100 the amount `501/1050` in lifetime wealth. -/
theorem paygGain_shrinking :
    paygGain (1 / 10) (99 / 100) (101 / 100) (21 / 20) 100 = -(501 / 1050) := by
  norm_num [paygGain]

/-- A worked example with growing population: `G = 11/10`, `Γ = 1`, `R = 1`. The same worker gains
one unit. -/
theorem paygGain_growing : paygGain (1 / 10) (11 / 10) 1 1 100 = 1 := by
  norm_num [paygGain]

end MathEconLib.Examples.Macroeconomics.PayAsYouGo
