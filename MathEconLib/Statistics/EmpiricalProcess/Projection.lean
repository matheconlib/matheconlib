/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.SecondMoment
public import MathEconLib.Statistics.EmpiricalProcess.Limit
public import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Gaussian projections of tight normalized sums -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The variance of a continuous linear projection of the first observation. -/
def projectionVariance (X : ℕ → Ω → E) (μ : Measure Ω) (L : E →L[ℝ] ℝ) : ℝ :=
  Var[L ∘ X 0; μ]

/-- The centered real Gaussian prescribed by the projection variance. -/
def projectedGaussian (X : ℕ → Ω → E) (μ : Measure Ω) (L : E →L[ℝ] ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (projectionVariance X μ L).toNNReal, inferInstance⟩

/-- The law of the square-root normalized sum. -/
def normalizedLaw (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) : ProbabilityMeasure E :=
  ⟨μ.map (normalized X n), inferInstance⟩

/-- Scalar CLT for every continuous linear projection of centered iid sums. -/
theorem projected_limit (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (L : E →L[ℝ] ℝ) :
    Tendsto (fun n => (normalizedLaw X μ n).map L) atTop
      (𝓝 (projectedGaussian X μ L)) := by
  have hm : ∀ i, AEMeasurable (X i) μ := fun i => (hident i).aemeasurable_fst
  have hc : ∫ ω, L (X 0 ω) ∂μ = 0 := by
    rw [L.integral_comp_comm (hLp.integrable (by norm_num)), hcenter, map_zero]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i => L ∘ X i) (P := μ)
    (HasLaw.id (μ := gaussianReal 0 (projectionVariance X μ L).toNNReal))
    (L.comp_memLp' hLp)
    (hindep.comp (fun _ => L) (fun _ => L.continuous.measurable))
    (fun i => (hident i).comp L.continuous.measurable)
  have heq (n : ℕ) :
      (fun ω => (Real.sqrt n)⁻¹ *
        (∑ k ∈ Finset.range n, (L ∘ X k) ω - n * ∫ ω, (L ∘ X 0) ω ∂μ)) =
      L ∘ normalized X n := by
    funext ω
    simp [hc, normalized, map_smul, map_sum]
  have hmap (n : ℕ) : (normalizedLaw X μ n).map L =
      (⟨μ.map (L ∘ normalized X n), inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact L.continuous.measurable.aemeasurable.map_map_of_aemeasurable
      (aemeasurable_normalized hm n)
  simpa only [heq, Measure.map_id, ← hmap, projectedGaussian] using hclt.tendsto

/-- Tightness and the scalar CLT yield a Banach-space limit with the prescribed
Gaussian law along every continuous linear functional. -/
theorem exists_gaussian_limit_of_tight
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hLp : MemLp (X 0) 2 μ) (hcenter : ∫ ω, X 0 ω ∂μ = 0)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hT : IsTightMeasureSet (Set.range (fun n => (normalizedLaw X μ n : Measure E)))) :
    ∃ Q : ProbabilityMeasure E,
      TendstoInDistribution (normalized X) atTop id (fun _ => μ) (Q : Measure E) ∧
      ∀ L : E →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L := by
  obtain ⟨Q, hQ, hproj⟩ := exists_limit_of_tight_of_projections
    (normalizedLaw X μ) (projectedGaussian X μ) hT
    (projected_limit X μ hLp hcenter hindep hident)
  refine ⟨Q, ⟨fun n => aemeasurable_normalized
    (fun i => (hident i).aemeasurable_fst) n, aemeasurable_id, ?_⟩, hproj⟩
  have htarget : (⟨(Q : Measure E).map id, inferInstance⟩ : ProbabilityMeasure E) = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  change Tendsto (β := ProbabilityMeasure E)
    (fun n => ⟨μ.map (normalized X n), inferInstance⟩)
    atTop (𝓝 Q) at hQ
  simpa only [htarget] using hQ

end MathEconLib.Statistics.EmpiricalProcess
