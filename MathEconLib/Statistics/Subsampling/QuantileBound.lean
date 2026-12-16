/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalQuantile
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith

/-!
# Quantile calibration for arbitrary finite block arrays

A deterministic threshold separates the target tail from the event that the
empirical strict lower tail is too large. No sampling design or independence
premise is needed. Feasible blocks may depend on the full sample: their errors
enter only through the fraction of blocks whose error exceeds a tolerance.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace MathEconLib.Statistics.Subsampling

/-- The fraction of block values whose absolute approximation error exceeds a tolerance. -/
def badFraction {ι : Type*} [Fintype ι] (Y Z : ι → ℝ) (a : ℝ) : ℝ :=
  (∑ i, if a < |Y i - Z i| then (1 : ℝ) else 0) / Fintype.card ι

/-- Uniformly bounded block errors give zero bad fraction. -/
theorem badFraction_zero {ι : Type*} [Fintype ι] {Y Z : ι → ℝ} {a : ℝ}
    (h : ∀ i, |Y i - Z i| ≤ a) : badFraction Y Z a = 0 := by
  simp [badFraction, fun i => not_lt_of_ge (h i)]

/-- The feasible strict lower tail is bounded by a shifted ideal tail plus the bad fraction. -/
theorem below_le_below_add_badFraction {ι : Type*} [Fintype ι]
    (Y Z : ι → ℝ) (c a : ℝ) :
    Quantile.below Z c ≤ Quantile.below Y (c + a) + badFraction Y Z a := by
  classical
  unfold Quantile.below badFraction
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : Z i < c
  · by_cases hb : a < |Y i - Z i|
    · simp only [hz, hb, ↓reduceIte]
      split_ifs <;> norm_num
    · have herr : Y i - Z i ≤ a := (le_abs_self _).trans (le_of_not_gt hb)
      have hy : Y i < c + a := by linarith
      simp [hz, hb, hy]
  · simp only [hz, ↓reduceIte]
    positivity

/-- A deterministic threshold calibrates any statistic against a finite empirical quantile. -/
theorem quantile_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (Z : Ω → ι → ℝ)
    (hU : Measurable U) {c p η r : ℝ} (hp1 : p ≤ 1)
    (hhi : p - η ≤ μ.real {ω | U ω ≤ c})
    (hlo : μ.real {ω | p ≤ Quantile.below (Z ω) c} ≤ r) :
    μ.real {ω | Quantile.empiricalCutoff (Z ω) p < U ω} ≤ 1 - p + η + r := by
  let A := {ω | U ω ≤ c}
  have hA : MeasurableSet A := measurableSet_le hU measurable_const
  have hsplit : {ω | Quantile.empiricalCutoff (Z ω) p < U ω} ⊆
      Aᶜ ∪ {ω | p ≤ Quantile.below (Z ω) c} := by
    intro ω hω
    by_cases ha : ω ∈ A
    · right
      change p ≤ Quantile.below (Z ω) c
      change Quantile.empiricalCutoff (Z ω) p < U ω at hω
      change U ω ≤ c at ha
      apply le_of_not_gt
      intro h
      have hc := Quantile.le_empiricalCutoff_of_below hp1 h
      exact (not_lt_of_ge hc) (hω.trans_le ha)
    · exact Or.inl ha
  have h := (measureReal_mono (μ := μ) hsplit).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hA] at h
  change p - η ≤ μ.real A at hhi
  linarith

/-- Calibration transfers from ideal blocks to arbitrarily dependent feasible blocks. -/
theorem quantile_bound_of_approx {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (Y Z : Ω → ι → ℝ) (hU : Measurable U)
    {c p η r a γ s : ℝ} (hp1 : p ≤ 1)
    (hhi : p - η ≤ μ.real {ω | U ω ≤ c})
    (hlo : μ.real {ω | p - γ ≤ Quantile.below (Y ω) (c + a)} ≤ r)
    (hbad : μ.real {ω | γ ≤ badFraction (Y ω) (Z ω) a} ≤ s) :
    μ.real {ω | Quantile.empiricalCutoff (Z ω) p < U ω} ≤
      1 - p + η + (r + s) := by
  apply quantile_bound μ U Z hU hp1 hhi
  have hsplit : {ω | p ≤ Quantile.below (Z ω) c} ⊆
      {ω | p - γ ≤ Quantile.below (Y ω) (c + a)} ∪
      {ω | γ ≤ badFraction (Y ω) (Z ω) a} := by
    intro ω hω
    by_cases hy : p - γ ≤ Quantile.below (Y ω) (c + a)
    · exact Or.inl hy
    · right
      have h := below_le_below_add_badFraction (Y ω) (Z ω) c a
      dsimp at hω ⊢
      linarith [lt_of_not_ge hy]
  exact (measureReal_mono hsplit).trans
    ((measureReal_union_le _ _).trans (add_le_add hlo hbad))

end MathEconLib.Statistics.Subsampling
