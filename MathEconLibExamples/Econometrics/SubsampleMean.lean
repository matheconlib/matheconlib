/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Gaussian
public import MathEconLib.Statistics.Subsampling.PartitionInterval
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.FieldSimp

/-!
# Subsampling confidence intervals for the population mean

For iid real observations with a finite second moment, Mathlib's central limit
theorem and the continuous mapping theorem establish the absolute Gaussian
limit. The feasible block scores are centered at the full-sample empirical mean.
Positive variance gives a continuous first quantile crossing. Both designs
use the same limit and normalization. Only the block counts differ.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace MathEconLib.Examples.Econometrics.SubsampleMean

open MathEconLib.Statistics.Subsampling

/-- The empirical mean, with zero used for an empty sample. -/
def mean (n : ℕ) (x : Fin n → ℝ) : ℝ := (∑ i, x i) / (n : ℝ)

/-- The empirical mean is measurable for every sample size. -/
theorem measurable_mean (n : ℕ) : Measurable (mean n) := by
  unfold mean
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The normalized mean error equals the absolute centered sum used in the CLT. -/
theorem mean_abs_identity (P : Sample Ω ℝ) (n : ℕ) (ω : Ω) :
    Real.sqrt (n : ℝ) * |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ| =
    |(Real.sqrt (n : ℝ))⁻¹ *
      ((∑ k ∈ Finset.range n, P.X k ω) - n * ∫ ω, P.X 0 ω ∂P.μ)| := by
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  have heq : Real.sqrt (n : ℝ) * (mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ) =
      (Real.sqrt (n : ℝ))⁻¹ * ((∑ k ∈ Finset.range n, P.X k ω) - n * ∫ ω, P.X 0 ω ∂P.μ) := by
    unfold mean Sample.data
    rw [show (∑ i : Fin n, P.X (i : ℕ) ω) = ∑ k ∈ Finset.range n, P.X k ω from
      Fin.sum_univ_eq_sum_range (fun k => P.X k ω) n]
    by_cases hn : n = 0
    · subst n
      simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hs : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hs' : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      field_simp
      rw [hs]
  simpa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using congrArg abs heq

/-- Finite second moments and iid sampling imply an absolute Gaussian limit. -/
theorem mean_abs_clt (P : Sample Ω ℝ) (hX : MemLp (P.X 0) 2 P.μ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) * |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ|)
      atTop (fun x : ℝ => |x|) (fun _ => P.μ)
      (gaussianReal 0 (Var[P.X 0; P.μ]).toNNReal) := by
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (Var[P.X 0; P.μ]).toNNReal)
    (Y := id) HasLaw.id hX P.independent P.identical).continuous_comp continuous_abs
  simpa only [Function.comp_def, id_eq, ← mean_abs_identity] using h

/-- The law of the normalized absolute mean error converges weakly. -/
theorem mean_root_weak (P : Sample Ω ℝ) (hX : MemLp (P.X 0) 2 P.μ) :
    Tendsto (rootLaw P
      (absoluteRoot mean (fun n => Real.sqrt (n : ℝ)) (∫ ω, P.X 0 ω ∂P.μ))
      (measurable_absoluteRoot mean measurable_mean _ _)) atTop
      (𝓝 (absoluteGaussian (Var[P.X 0; P.μ]).toNNReal)) := by
  exact (mean_abs_clt P hX).tendsto

/-- Centered subsampling intervals cover the population mean asymptotically.
The second-moment premise supplies the CLT; the limit quantile assumptions
specify the probability level at which calibration is requested. -/
theorem mean_interval_coverage (P : Sample Ω ℝ) (hX : MemLp (P.X 0) 2 P.μ)
    {b : ℕ → ℕ} (hb : BlockRate b) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤
      (absoluteGaussian (Var[P.X 0; P.μ]).toNNReal : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ =>
      (absoluteGaussian (Var[P.X 0; P.μ]).toNNReal : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ| ≤
        centeredRadius P mean (fun k => Real.sqrt (k : ℝ)) n (b n) p ω} := by
  exact centered_interval_coverage P mean measurable_mean _ _ hb sqrt_scale_pos
    (sqrt_scale_ratio hb.small) _ (mean_root_weak P hX) hp0 hp1 hq hcont

/-- Positive finite variance suffices for asymptotic coverage of the population mean,
without additional weak-convergence or limit-quantile assumptions. -/
theorem mean_interval_coverage_of_pos (P : Sample Ω ℝ) (hX : MemLp (P.X 0) 2 P.μ)
    (hv : 0 < Var[P.X 0; P.μ]) {b : ℕ → ℕ} (hb : BlockRate b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ| ≤
        centeredRadius P mean (fun k => Real.sqrt (k : ℝ)) n (b n) p ω} := by
  exact sqrt_gaussian_interval_coverage P mean measurable_mean _ hb
    (Real.toNNReal_pos.mpr hv) (mean_root_weak P hX) hp0 hp1

/-- The same mean CLT supports the cheaper disjoint-block interval.
Only the complete blocks contribute to the cutoff. -/
theorem mean_partition_coverage (P : Sample Ω ℝ) (hX : MemLp (P.X 0) 2 P.μ)
    (hv : 0 < Var[P.X 0; P.μ]) {b : ℕ → ℕ} (hb : BlockRate b)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      p - ε ≤ P.μ.real {ω | |mean n (P.data n ω) - ∫ ω, P.X 0 ω ∂P.μ| ≤
        partitionRadius P mean (fun k => Real.sqrt (k : ℝ)) n (b n) p ω} := by
  let : NullSingletonClass (absoluteGaussian (Var[P.X 0; P.μ]).toNNReal : Measure ℝ) :=
    nullSingletonClass_absoluteGaussian (ne_of_gt (Real.toNNReal_pos.mpr hv))
  obtain ⟨q, hq, hc⟩ := exists_continuous_crossing
    (absoluteGaussian (Var[P.X 0; P.μ]).toNNReal) hp0 hp1
  exact partition_interval_coverage P mean measurable_mean _ _ hb sqrt_scale_pos
    (sqrt_scale_ratio hb.small) _ (mean_root_weak P hX) hp0 hp1 hq hc

end MathEconLib.Examples.Econometrics.SubsampleMean
