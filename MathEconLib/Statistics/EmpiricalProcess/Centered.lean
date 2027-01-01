/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.EmpiricalProcess.Hilbert
import Mathlib.Probability.Moments.Variance

/-!
# From raw observations to a centered empirical process

The same definitions apply when one observation is a vector, a sequence of
features, or a continuous function. Centering uses the population mean of one
observation. The covariance of every limiting contrast is computed from the
original, uncentered observation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace MathEconLib.Statistics.EmpiricalProcess

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Center all observations at the population mean of the first. -/
def center (X : ℕ → Ω → E) (μ : Measure Ω) (i : ℕ) (ω : Ω) : E :=
  X i ω - ∫ z, X 0 z ∂μ

/-- The empirical process as the normalized sum of the centered observations. -/
def empirical (X : ℕ → Ω → E) (μ : Measure Ω) : ℕ → Ω → E :=
  normalized (center X μ)

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {X : ℕ → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The primitive sampling assumptions are preserved by population centering. -/
theorem centered_iid (hLp : MemLp (X 0) 2 μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    MemLp (center X μ 0) 2 μ ∧ (∫ ω, center X μ 0 ω ∂μ) = 0 ∧
    iIndepFun (center X μ) μ ∧ ∀ i, IdentDistrib (center X μ i) (center X μ 0) μ μ := by
  let c := ∫ ω, X 0 ω ∂μ
  have hm : Measurable (fun x : E => x - c) := measurable_id.sub measurable_const
  refine ⟨hLp.sub (memLp_const c), ?_, hi.comp (fun _ x => x - c) (fun _ => hm),
    fun i => (hd i).comp hm⟩
  unfold center
  rw [integral_sub (hLp.integrable (by norm_num)) (integrable_const _)]
  simp

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Subtracting the mean leaves every projection variance unchanged. -/
theorem projectedGaussian_center (hLp : MemLp (X 0) 2 μ) (L : E →L[ℝ] ℝ) :
    projectedGaussian (center X μ) μ L = projectedGaussian X μ L := by
  have he : L ∘ center X μ 0 = fun ω => (L ∘ X 0) ω - L (∫ z, X 0 z ∂μ) := by
    ext ω
    simp [center]
  apply ProbabilityMeasure.toMeasure_injective
  change gaussianReal 0 (Var[L ∘ center X μ 0; μ]).toNNReal =
    gaussianReal 0 (Var[L ∘ X 0; μ]).toNNReal
  rw [he, variance_sub_const (L.comp_memLp' hLp).aestronglyMeasurable]

/-- An empirical-process CLT for raw iid observations in a real separable Hilbert
space. Finite second moment is the only moment condition. -/
theorem empirical_clt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (Y : ℕ → Ω → H) (P : Measure Ω) [IsProbabilityMeasure P]
    (hLp : MemLp (Y 0) 2 P) (hi : iIndepFun Y P)
    (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P) :
    ∃ Q : ProbabilityMeasure H,
      TendstoInDistribution (empirical Y P) atTop id (fun _ => P) (Q : Measure H) ∧
      ∀ L : H →L[ℝ] ℝ, Q.map L = projectedGaussian Y P L := by
  obtain ⟨hL, hm, hi', hd'⟩ := centered_iid hLp hi hd
  obtain ⟨Q, hQ, hproj⟩ := exists_gaussian_limit_hilbert (center Y P) P hL hm hi' hd'
  exact ⟨Q, hQ, fun L => (hproj L).trans (projectedGaussian_center hLp L)⟩

end MathEconLib.Statistics.EmpiricalProcess
