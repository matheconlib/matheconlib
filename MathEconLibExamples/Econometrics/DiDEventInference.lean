/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDEventStudy
public import MathEconLibExamples.Econometrics.DiDWeighted

/-!
# Pointwise event-time inference from independent sampling blocks

The cohort weights and event time are fixed. One block may reuse controls and have
arbitrary dependence across arms and cohorts. Independence is imposed only across
blocks by the product sampling law. The score bounds are explicit almost-sure
premises for the entire weighted block score. Coverage is pointwise at this event
time. Simultaneous bands and estimated weights are outside its scope.
-/

@[expose] public section

open BigOperators MeasureTheory ProbabilityTheory
open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.EventStudy

variable {Ω Ξ : Type*} [Fintype Ω]
    {D : Panel Ω} {G : Finset ℤ} {lag : ℕ}

/-- One observed change gap within a block, before averaging over cohorts. -/
noncomputable def gap (S : EventStudy D G lag) (T C : G → Ξ → Ω) (g : G) (z : Ξ) : ℝ :=
  (D.observed (g.val + lag) (T g z) - D.observed (S.baseline g) (T g z)) -
  (D.observed (g.val + lag) (C g z) - D.observed (S.baseline g) (C g z))

/-- The fixed weighted change gap in one sampling block. -/
noncomputable def blockScore (S : EventStudy D G lag) (weights : FinDist G)
    (T C : G → Ξ → Ω) (z : Ξ) : ℝ :=
  Weighted.score weights (S.gap T C) z

/-- Common bounds on all component gaps also bound their fixed convex average. -/
theorem blockScore_mem_Icc (S : EventStudy D G lag) (weights : FinDist G)
    (T C : G → Ξ → Ω) (z : Ξ) (L U : ℝ)
    (bounded : ∀ g : G,
      (D.observed (g.val + lag) (T g z) - D.observed (S.baseline g) (T g z)) -
      (D.observed (g.val + lag) (C g z) - D.observed (S.baseline g) (C g z)) ∈
        Set.Icc L U) : S.blockScore weights T C z ∈ Set.Icc L U :=
  Weighted.score_mem_Icc weights (S.gap T C) z L U bounded

variable [Fintype Ξ]

/-- The marginal laws of the arms determine the expected block score even with
shared controls. We specify each marginal through its expectations of all functions. -/
theorem blockScore_expect (S : EventStudy D G lag) (weights : FinDist G)
    (B : FinDist Ξ) (T C : G → Ξ → Ω)
    (target : ∀ (g : G) (f : Ω → ℝ),
      B.expect (fun z ↦ f (T g z)) = mean D (some g.val) (S.target_pos g) f)
    (control : ∀ (g : G) (f : Ω → ℝ),
      B.expect (fun z ↦ f (C g z)) = mean D (S.control g) (S.control_pos g) f) :
    B.expect (S.blockScore weights T C) = weights.expect S.contrast := by
  apply Weighted.score_expect weights B (S.gap T C) S.contrast
  intro g
  have hT := target g (D.observed (g.val + lag) - D.observed (S.baseline g))
  have hC := control g (D.observed (g.val + lag) - D.observed (S.baseline g))
  rw [contrast, ← hT, ← hC]
  simp [gap, FinDist.expect_eq_sum, mul_sub, Finset.sum_sub_distrib]

/-- Average the scores from `N` blocks. -/
noncomputable def blockAverage (S : EventStudy D G lag) (weights : FinDist G)
    (T C : G → Ξ → Ω) (N : ℕ) (z : Fin N → Ξ) : ℝ :=
  Weighted.average weights (S.gap T C) N z

variable [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

/-- The centered average has Hoeffding proxy equal to the squared half-range of
one block score divided by the number of independent blocks. -/
theorem blockAverage_subGaussian (S : EventStudy D G lag) (weights : FinDist G)
    (B : FinDist Ξ) (T C : G → Ξ → Ω) {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (bounded : ∀ᵐ z ∂B.toMeasure, S.blockScore weights T C z ∈ Set.Icc L U) :
    HasSubgaussianMGF
      (fun z : Fin N → Ξ ↦ S.blockAverage weights T C N z -
        B.expect (S.blockScore weights T C))
      ((‖U - L‖₊ / 2) ^ 2 / (N : ℝ≥0))
      (Measure.pi (fun _ : Fin N ↦ B.toMeasure)) :=
  Weighted.average_subGaussian weights B (S.gap T C) hN L U bounded

/-- Pointwise coverage for the fixed weighted ATT, under causal identification,
correct arm marginals, bounded block scores, and independent repeated blocks. -/
theorem blockAverage_att_coverage (S : EventStudy D G lag) (weights : FinDist G)
    (B : FinDist Ξ) (T C : G → Ξ → Ω) {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (target : ∀ (g : G) (f : Ω → ℝ),
      B.expect (fun z ↦ f (T g z)) = mean D (some g.val) (S.target_pos g) f)
    (control : ∀ (g : G) (f : Ω → ℝ),
      B.expect (fun z ↦ f (C g z)) = mean D (S.control g) (S.control_pos g) f)
    (consistent : ∀ s i, D.observed s i = D.potential (D.cohort i) s i)
    (anticipation : ∀ s k i, D.cohort i = some k → s + S.a < k →
      D.potential (some k) s i = D.potential none s i)
    (parallel : ∀ g : G,
      mean D (some g.val) (S.target_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g)) =
      mean D (S.control g) (S.control_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g)))
    (bounded : ∀ᵐ z ∂B.toMeasure, S.blockScore weights T C z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ B.toMeasure)).real
      {z | weights.expect (fun g ↦ effect D (some g.val) (S.target_pos g) (g.val + lag)) ∈
        Set.Icc (S.blockAverage weights T C N z - radius ((‖U - L‖₊ / 2) ^ 2 / N) α)
          (S.blockAverage weights T C N z + radius ((‖U - L‖₊ / 2) ^ 2 / N) α)} := by
  have h := S.blockAverage_subGaussian weights B T C hN L U bounded
  rw [S.blockScore_expect weights B T C target control,
    S.weightedContrast_eq weights consistent anticipation parallel] at h
  exact coverage_ge (measurable_of_finite _) h hα hα'

end MathEconLib.Examples.Econometrics.StaggeredDiD.EventStudy
