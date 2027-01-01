/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds for averages of dependent statistics

Chebyshev's inequality and an upper bound on the number of correlated pairs
give a variance bound with explicit constants.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace MathEconLib.Statistics.Subsampling.Oracle
open scoped Classical in
/-- The real indicator of a measurable event is square-integrable and has variance at most one. -/
theorem indicator_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) :
    MemLp (fun ω => if ω ∈ E then (1 : ℝ) else 0) 2 μ ∧
      variance (fun ω => if ω ∈ E then (1 : ℝ) else 0) μ ≤ 1 := by
  classical
  have hm : Measurable (fun ω => if ω ∈ E then (1 : ℝ) else 0) :=
    measurable_const.ite hE measurable_const
  have hb : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ (if ω ∈ E then (1 : ℝ) else 0) ∧
      (if ω ∈ E then (1 : ℝ) else 0) ≤ 1 :=
    Eventually.of_forall (fun ω => by split_ifs <;> norm_num)
  refine ⟨memLp_of_bounded hb hm.aestronglyMeasurable 2, ?_⟩
  have h := variance_le_sq_of_bounded hb hm.aemeasurable
  norm_num at h ⊢
  linarith

/-- Chebyshev's inequality with a real-valued outer probability. -/
theorem real_chebyshev {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |X ω - ∫ t, X t ∂μ|} ≤ variance X μ / δ ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hX hδ)
  simpa [Measure.real, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ)
    (sq_nonneg δ))] using h

/-- Number of potentially dependent ordered pairs divided by the squared family size. -/
noncomputable def overlapFraction {ι : Type*} [Fintype ι] (R : ι → ι → Prop) : ℝ := by
  classical
  exact (∑ i, ∑ j, if R i j then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) ^ 2

/-- Covariance expansion gives a variance bound even though overlapping subsamples
are dependent. Neither identical laws nor nonnegative covariances are required. -/
theorem variance_average_le_overlap {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (R : ι → ι → Prop)
    (hY : ∀ i, MemLp (Y i) 2 μ)
    (hzero : ∀ i j, ¬ R i j → covariance (Y i) (Y j) μ = 0)
    (hbound : ∀ i j, R i j → covariance (Y i) (Y j) μ ≤ 1) :
    variance (fun ω => (∑ i, Y i ω) / Fintype.card ι) μ ≤ overlapFraction R := by
  classical
  simp only [div_eq_mul_inv, variance_mul_const, variance_fun_sum hY]
  have hcov : (∑ i, ∑ j, covariance (Y i) (Y j) μ) ≤
      ∑ i, ∑ j, if R i j then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : R i j
    · simpa [h] using hbound i j h
    · simp [h, hzero i j h]
  simpa [overlapFraction, div_eq_mul_inv, inv_pow] using
    mul_le_mul_of_nonneg_right hcov (sq_nonneg ((Fintype.card ι : ℝ)⁻¹))

/-- A finite average inherits the common mean of its summands. -/
theorem integral_average_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → ℝ) (m : ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hm : ∀ i, (∫ ω, Y i ω ∂μ) = m) :
    (∫ ω, (∑ i, Y i ω) / Fintype.card ι ∂μ) = m := by
  classical
  rw [integral_div, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ m (by exact_mod_cast Fintype.card_ne_zero)

end MathEconLib.Statistics.Subsampling.Oracle
