/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilities for a market in rare claims

The reference law is geometric with parameter `1/2`. A second law skips state zero
and is geometric with parameter `1/3` on the positive integers. Their mixtures
will realize a half-open interval of prices for a claim on state zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace MathEconLib.Examples.RareClaims

noncomputable section

/-- Geometric parameter for the reference law. -/
def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Geometric parameter after skipping the initial state. -/
def third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

private lemma half_ne : half ≠ 0 := by
  intro h
  have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at this

private lemma third_ne : third ≠ 0 := by
  intro h
  have : (1 / 3 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at this

/-- Reference probability, with full support on the natural numbers. -/
def law : Measure ℕ := geometricMeasure half

/-- The alternative law with zero mass at state zero. -/
def tail : Measure ℕ := (geometricMeasure third).map Nat.succ

instance : IsProbabilityMeasure law := isProbabilityMeasure_geometricMeasure

instance : IsProbabilityMeasure tail :=
  inferInstanceAs (IsProbabilityMeasure ((geometricMeasure third).map Nat.succ))

/-- The initial quote for asset `n` is the tail probability of state `n + 1`. -/
def quote (n : ℕ) : ℝ := (2 / 3 : ℝ) ^ n * (1 / 3)

/-- Ratio of the two probabilities of state `n + 1`. -/
def ratio (n : ℕ) : ℝ := (3 / 4 : ℝ) ^ n * (3 / 4)

theorem quote_pos (n : ℕ) : 0 < quote n := by unfold quote; positivity

theorem ratio_zero : Tendsto ratio atTop (𝓝 0) := by
  unfold ratio
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num)).mul_const (3 / 4)

theorem law_zero : law.real {0} = 1 / 2 := by
  rw [law, geometricMeasure_real_singleton half_ne, pow_zero, one_mul]
  rfl

theorem law_succ (n : ℕ) : law.real {n + 1} = quote n * ratio n := by
  rw [law, geometricMeasure_real_singleton half_ne]
  change (1 - 1 / 2 : ℝ) ^ (n + 1) * (1 / 2) = _
  unfold quote ratio
  rw [pow_succ, mul_mul_mul_comm ((2 / 3 : ℝ) ^ n), ← mul_pow]
  norm_num
  ring

theorem tail_zero : tail.real {0} = 0 := by
  rw [measureReal_def, tail, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), show Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ by ext; simp]
  simp

theorem tail_succ (n : ℕ) : tail.real {n + 1} = quote n := by
  rw [measureReal_def, tail, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), show Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} by ext; simp]
  change (geometricMeasure third).real {n} = _
  rw [geometricMeasure_real_singleton third_ne]
  change (1 - 1 / 3 : ℝ) ^ n * (1 / 3) = _
  norm_num [quote]

theorem law_pos (n : ℕ) : 0 < law.real {n} := by
  rw [law, geometricMeasure_real_singleton half_ne]
  change 0 < (1 - 1 / 2 : ℝ) ^ n * (1 / 2)
  positivity

/-- Under this law only the empty set is null. -/
theorem absolutelyContinuous_law (R : Measure ℕ) : R ≪ law := by
  intro A h
  have he : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
    have hz := measure_mono_null (Set.singleton_subset_iff.mpr hn) h
    exact (law_pos n).ne' (by simp [measureReal_def, hz])
  rw [he, measure_empty]

/-- Convex combination with weight `t` on the full-support law. -/
def blend (t : ℝ) : Measure ℕ :=
  ENNReal.ofReal t • law + ENNReal.ofReal (1 - t) • tail

theorem probability_blend {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (blend t) := by
  constructor
  rw [blend, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2)]
  simp

theorem law_ac_blend {t : ℝ} (h : 0 < t) : law ≪ blend t :=
  (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr h).ne').add_right _

theorem blend_real {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) (A : Set ℕ) :
    (blend t).real A = t * law.real A + (1 - t) * tail.real A := by
  rw [blend, measureReal_add_apply (by rw [smul_apply, smul_eq_mul]; finiteness)
    (by rw [smul_apply, smul_eq_mul]; finiteness)]
  simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h.1, ENNReal.toReal_ofReal (sub_nonneg.mpr h.2)]

end

end MathEconLib.Examples.RareClaims
