/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Projection
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Tactic.Linarith

/-!
# The covariance of the limiting process

All empirical-process CLTs in this directory specify the same family of
projection laws. These lemmas expose Mathlib's Gaussian interface and identify
the cross-covariance of any two readings, including distinct path evaluations.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {μ : Measure Ω}
  {Q : ProbabilityMeasure E}

/-- Read the projection characterization as Mathlib's Gaussian measure class. -/
theorem isGaussian_of_projectedGaussian
    (hp : ∀ L : E →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L) :
    IsGaussian (Q : Measure E) := by
  apply isGaussian_of_map_eq_gaussianReal
  exact fun L => ⟨0, (projectionVariance X μ L).toNNReal,
    congrArg ProbabilityMeasure.toMeasure (hp L)⟩

theorem variance_projection
    (hp : ∀ L : E →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L) (L : E →L[ℝ] ℝ) :
    Var[L; (Q : Measure E)] = Var[L ∘ X 0; μ] := by
  have he : (Q : Measure E).map L = gaussianReal 0 (projectionVariance X μ L).toNNReal :=
    congrArg ProbabilityMeasure.toMeasure (hp L)
  rw [← variance_id_map L.continuous.measurable.aemeasurable, he, variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (variance_nonneg _ _)

/-- The entire covariance kernel is inherited from a single observation. -/
theorem covariance_projection [IsProbabilityMeasure μ] (hLp : MemLp (X 0) 2 μ)
    (hp : ∀ L : E →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L) (L M : E →L[ℝ] ℝ) :
    cov[L, M; (Q : Measure E)] = cov[L ∘ X 0, M ∘ X 0; μ] := by
  have hG : IsGaussian (Q : Measure E) := isGaussian_of_projectedGaussian hp
  have hL := IsGaussian.memLp_dual (Q : Measure E) L 2 (by simp)
  have hM := IsGaussian.memLp_dual (Q : Measure E) M 2 (by simp)
  have h : Var[(L : E → ℝ) + (M : E → ℝ); (Q : Measure E)] =
      Var[(L ∘ X 0) + (M ∘ X 0); μ] := variance_projection hp (L + M)
  rw [variance_add hL hM, variance_add (L.comp_memLp' hLp) (M.comp_memLp' hLp),
    variance_projection hp L, variance_projection hp M] at h
  linarith only [h]

end MathEconLib.Statistics.EmpiricalProcess
