/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.SingleParameter.BeckerCrime
import Mathlib.Tactic.NormNum

/-!
# Least enforcement under a monetary fine cap

Extend the risk-neutral choice in `BeckerCrime` (Becker 1968, §II.B.3).
A planner targets a maximum aggregate offense rate. Raising conviction probability
costs resources, while the fine is a costless transfer bounded by an exogenous cap.
These planner assumptions and the results below are specific to this extension.

For a fixed gain distribution the cheapest probability, when attained, works with
the maximum fine. The infimum always meets the target for the *open* tail. Under
the existing commit-at-equality strategy, the remaining slack must also cover the
mass at the cutoff. A point mass shows why a compact policy space alone does not
guarantee a minimum. No model of collection costs, errors or welfare is imposed.
-/

@[expose] public section

open MathEconLib MeasureTheory ProbabilityTheory Set Filter

namespace MathEconLibExamples.SingleParameter

variable (D : ValueDistribution) (lo hi cap target : ℝ)

/-- Conviction probabilities for which some legal fine meets the crime target.
As in `crimeProblem`, the strategy applies even outside the reported type bounds. -/
noncomputable def enforcementLevels : Set ℝ :=
  {p | p ∈ Icc (0 : ℝ) 1 ∧ ∃ f ∈ Icc (0 : ℝ) cap,
    D.expectedAllocation (crimeProblem lo hi p f) ≤ target}

/-- At a given probability the capped fine gives the lowest achievable crime rate. -/
theorem mem_enforcementLevels_iff (hc : 0 ≤ cap) (p : ℝ) :
    p ∈ enforcementLevels D lo hi cap target ↔
      p ∈ Icc (0 : ℝ) 1 ∧ D.probAtLeast (p * cap) ≤ target := by
  constructor
  · rintro ⟨hp, f, hf, h⟩
    rw [crimeProblem_expectedAllocation_eq_probAtLeast] at h
    exact ⟨hp, (D.antitone_probAtLeast (mul_le_mul_of_nonneg_left hf.2 hp.1)).trans h⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, cap, ⟨hc, le_rfl⟩, ?_⟩
    rwa [crimeProblem_expectedAllocation_eq_probAtLeast]

/-- A resource ceiling on probability permits exactly the targets reached at both caps. -/
theorem enforcementLevels_exists_le_iff (hc : 0 ≤ cap) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    (∃ p ∈ enforcementLevels D lo hi cap target, p ≤ b) ↔
      D.probAtLeast (b * cap) ≤ target := by
  constructor
  · rintro ⟨p, hp, hpb⟩
    exact (D.antitone_probAtLeast (mul_le_mul_of_nonneg_right hpb hc)).trans
      ((mem_enforcementLevels_iff D lo hi cap target hc p).mp hp).2
  · exact fun h ↦ ⟨b, (mem_enforcementLevels_iff D lo hi cap target hc b).mpr ⟨hb, h⟩, le_rfl⟩

variable {D lo hi cap target} {a : ℝ}

private theorem enforcement_bounds (hne : (enforcementLevels D lo hi cap target).Nonempty)
    (ha : IsGLB (enforcementLevels D lo hi cap target) a) : a ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨ha.2 (fun _ h ↦ h.1.1), (ha.1 hp).trans hp.1.2⟩

/-- At the infimum, offenders strictly above the cutoff already fit the target.
Right continuity suffices even for discrete or mixed populations. -/
theorem enforcement_openTail_le (hc : 0 ≤ cap)
    (hne : (enforcementLevels D lo hi cap target).Nonempty)
    (ha : IsGLB (enforcementLevels D lo hi cap target) a) :
    1 - cdf (D : Measure ℝ) (a * cap) ≤ target := by
  have := ha.nhdsWithin_neBot hne
  have ht : Tendsto (fun p : ℝ ↦ p * cap) (nhdsWithin a (enforcementLevels D lo hi cap target))
      (nhdsWithin (a * cap) (Ici (a * cap))) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_id.mul continuous_const).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hp ↦ mul_le_mul_of_nonneg_right (ha.1 hp) hc⟩
  apply le_of_tendsto (tendsto_const_nhds.sub
    (((cdf (D : Measure ℝ)).right_continuous (a * cap)).tendsto.comp ht))
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  have h := ((mem_enforcementLevels_iff D lo hi cap target hc p).mp hp).2
  rw [D.probAtLeast_eq_one_sub_cdf_add_mass] at h
  exact (le_add_of_nonneg_right (D {p * cap}).property).trans h

/-- Exact attainment test. An atom prevents attainment precisely when its mass
exceeds the target slack left by the strict upper tail. -/
theorem enforcement_isLeast_iff (hc : 0 ≤ cap)
    (hne : (enforcementLevels D lo hi cap target).Nonempty)
    (ha : IsGLB (enforcementLevels D lo hi cap target) a) :
    IsLeast (enforcementLevels D lo hi cap target) a ↔
      (D {a * cap} : ℝ) ≤ target - (1 - cdf (D : Measure ℝ) (a * cap)) := by
  simp only [IsLeast, mem_enforcementLevels_iff D lo hi cap target hc, enforcement_bounds hne ha,
    ha.1, D.probAtLeast_eq_one_sub_cdf_add_mass, true_and, and_true, le_sub_iff_add_le']

/-- With no mass at the limiting cutoff, a feasible target has a least probability.
Only this one singleton needs to have zero mass. -/
theorem enforcement_isLeast_csInf (hc : 0 ≤ cap)
    (hne : (enforcementLevels D lo hi cap target).Nonempty)
    (hz : D {sInf (enforcementLevels D lo hi cap target) * cap} = 0) :
    IsLeast (enforcementLevels D lo hi cap target)
      (sInf (enforcementLevels D lo hi cap target)) := by
  have ha := isGLB_csInf hne ⟨0, fun _ h ↦ h.1.1⟩
  rw [enforcement_isLeast_iff hc hne ha, hz]
  exact sub_nonneg.mpr (enforcement_openTail_le hc hne ha)

/-- Strictly increasing enforcement expenditure has an attaining minimum exactly
when the probability infimum passes the atom test. No continuity of cost is needed. -/
theorem enforcement_minimum_cost_iff (hc : 0 ≤ cap)
    (hne : (enforcementLevels D lo hi cap target).Nonempty)
    (ha : IsGLB (enforcementLevels D lo hi cap target) a)
    {cost : ℝ → ℝ} (hcost : StrictMonoOn cost (Icc (0 : ℝ) 1)) :
    (∃ p ∈ enforcementLevels D lo hi cap target,
      ∀ q ∈ enforcementLevels D lo hi cap target, cost p ≤ cost q) ↔
      (D {a * cap} : ℝ) ≤ target - (1 - cdf (D : Measure ℝ) (a * cap)) := by
  rw [← enforcement_isLeast_iff hc hne ha]
  constructor
  · rintro ⟨p, hp, hmin⟩
    have hl : p ∈ lowerBounds (enforcementLevels D lo hi cap target) :=
      fun _ hq ↦ (hcost.le_iff_le hp.1 hq.1).mp (hmin _ hq)
    exact (le_antisymm (ha.1 hp) (ha.2 hl)).symm ▸ (show IsLeast _ p from ⟨hp, hl⟩)
  · exact fun h ↦ ⟨a, h.1, fun _ hq ↦ hcost.monotoneOn h.1.1 hq.1 (h.2 hq)⟩

/-- For a common nonnegative gain below a positive cap and any target below one
but at least zero, the feasible interval is open at its lower endpoint. -/
theorem enforcementLevels_dirac {v : ℝ} (hv : 0 ≤ v) (hc : v < cap)
    (ht : target ∈ Ico (0 : ℝ) 1) (l u : ℝ) :
    enforcementLevels (Measure.dirac v).toProbabilityMeasure l u cap target =
      Ioc (v / cap) 1 := by
  have hpos := hv.trans_lt hc
  ext p
  rw [mem_enforcementLevels_iff _ _ _ _ _ hpos.le, mem_Ioc, div_lt_iff₀ hpos]
  by_cases h : p * cap ≤ v
  · simp [ValueDistribution.probAtLeast, ProbabilityMeasure.coeFn_def, h,
      not_lt.mpr h, not_le.mpr ht.2]
  · have hp : 0 ≤ p := (div_nonneg hv hpos.le).trans
      ((div_lt_iff₀ hpos).mpr (lt_of_not_ge h)).le
    simp [ValueDistribution.probAtLeast, ProbabilityMeasure.coeFn_def, h,
      lt_of_not_ge h, ht.1, hp]

/-- Even with a compact policy rectangle and linear costs, every feasible
probability admits a strictly cheaper feasible probability. -/
example :
    let S := enforcementLevels (Measure.dirac (1 : ℝ)).toProbabilityMeasure 0 2 2 0
    S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, q < p := by
  dsimp only
  rw [enforcementLevels_dirac (by norm_num) (by norm_num) (by norm_num [mem_Ico])]
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := exists_between hp.1
  exact ⟨q, ⟨hq, hqp.le.trans hp.2⟩, hqp⟩

/-- A binding atom can also be affordable. With all gains zero and target one,
the entire population offends at the least probability. -/
example :
    let D : ValueDistribution := (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    IsLeast (enforcementLevels D 0 1 2 1) 0 ∧
      D.expectedAllocation (crimeProblem 0 1 0 2) = 1 := by
  dsimp only
  refine ⟨⟨?_, fun _ hp ↦ hp.1.1⟩, ?_⟩
  · rw [mem_enforcementLevels_iff _ _ _ _ _ (by norm_num)]
    exact ⟨by norm_num, ValueDistribution.probAtLeast_le_one _ _⟩
  · rw [crimeProblem_expectedAllocation_eq_probAtLeast]
    norm_num [ValueDistribution.probAtLeast, ProbabilityMeasure.coeFn_def]

end MathEconLibExamples.SingleParameter
