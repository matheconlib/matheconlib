/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDSensitivity
public import MathEconLibExamples.Econometrics.DiDSampling

/-!
# Sensitivity-band calibration from independent bounded clusters

Independent cluster states follow arbitrary finite laws. Each state may encode
dependent observations within its cluster, and all contrasts may reuse the same
clusters. Deterministic weights and almost-sure score bounds give Hoeffding
radii for simultaneous coverage of the public identified set over all
control-specific sensitivity budgets.

Applications must justify independence across clusters, the score bounds, and
the equality of weighted expectations to the population contrasts. This result
uses supplied bounds; it does not construct a cluster-robust variance estimator.
-/

@[expose] public section

open BigOperators MeasureTheory ProbabilityTheory
open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C Ω K S : Type*} [Fintype C] [Fintype Ω] [Fintype K] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {D : Panel Ω}

/-- Independent bounded cluster scores calibrate simultaneous sensitivity-band
coverage. Dependence within a cluster and reuse of clusters across controls are
unrestricted. Weights, bounds, and error allocations are deterministic inputs. -/
theorem Design.public_failure_le_of_bounded_clusters (A : Design D C)
    (law : K → FinDist S) (f : C → K → S → ℝ) (w lo hi : C → K → ℝ)
    (bounded : ∀ c k, ∀ᵐ s ∂(law k).toMeasure,
      f c k s ∈ Set.Icc (lo c k) (hi c k))
    (centered : ∀ c, (∑ k, w c k * (law k).expect (f c k)) = A.contrast c)
    {α : C → ℝ} (hα : ∀ c, 0 < α c) (hα' : ∀ c, α c < 1) :
    (Measure.pi (fun k ↦ (law k).toMeasure)).real
      {z | ∃ δ : C → ℝ, ¬ MathEconLib.Identification.identifiedSet
        (A.admissible δ) (observedSchedule D) A.att D.observed ⊆
        band (fun c ↦ ∑ k, w c k * f c k (z k))
          (fun c ↦ δ c + radius
            (∑ k, ‖w c k‖₊ ^ 2 * (‖hi c k - lo c k‖₊ / 2) ^ 2) (α c))} ≤
      ∑ c, α c := by
  apply A.public_failure_le_of_joint
  apply simultaneous_noncoverage_le (hα := hα) (hα' := hα')
  intro c
  simpa only [centered c] using
    weighted_subGaussian law (f c) (w c) (lo c) (hi c) (bounded c)

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
