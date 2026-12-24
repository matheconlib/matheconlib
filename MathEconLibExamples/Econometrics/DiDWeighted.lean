/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Aggregation
public import MathEconLibExamples.Econometrics.DiDSampling
public import MathEconLibExamples.Econometrics.DiDConfidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fixed weighted aggregation and pointwise inference

An arbitrary finite index type can represent selected cohort-time cells. Fixed
nonnegative weights sum to one, as in the aggregate targets in Baker, Callaway,
Cunningham, Goodman-Bacon and Sant'Anna (2026), *Difference-in-Differences Designs:
A Practitioner's Guide*, [Section 5.2.4](https://psantanna.com/files/DiD_JEL.pdf#page=45).
Identification of each cell is supplied through its score expectation.

All cell scores within one sampling block may be dependent, including through
shared controls. The product sampling law imposes independent identically
distributed blocks. Known almost-sure bounds on the entire weighted block score
give finite-sample pointwise Hoeffding intervals. The finite-sample bound is a separate extension.
Estimated weights, estimated score bounds and simultaneous bands are outside its scope.
-/

@[expose] public section

open BigOperators MeasureTheory ProbabilityTheory
open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Weighted

variable {K Ξ : Type*} [Fintype K] [Fintype Ξ]

variable [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]

/-- The centered average has Hoeffding proxy equal to the squared half-range of
one aggregate block score divided by the number of independent blocks. -/
theorem average_subGaussian (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (bounded : ∀ᵐ z ∂B.toMeasure, score w φ z ∈ Set.Icc L U) :
    HasSubgaussianMGF
      (fun z : Fin N → Ξ ↦ average w φ N z - B.expect (score w φ))
      ((‖U - L‖₊ / 2) ^ 2 / (N : ℝ≥0))
      (Measure.pi (fun _ : Fin N ↦ B.toMeasure)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h := weighted_subGaussian (fun _ : Fin N ↦ B)
    (fun _ ↦ score w φ) (fun _ ↦ 1 / (N : ℝ))
    (fun _ ↦ L) (fun _ ↦ U) (fun _ ↦ bounded)
  have hmean : (∑ _ : Fin N, (1 / (N : ℝ)) * B.expect (score w φ)) =
      B.expect (score w φ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hmean] at h
  convert h using 1
  · rfl
  · apply NNReal.coe_injective
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Pointwise coverage of a fixed weighted target under the supplied cell
expectation identities, known block bounds, and independent repeated blocks. -/
theorem coverage (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ) (τ : K → ℝ)
    {N : ℕ} (hN : 0 < N) (L U : ℝ) (h : ∀ k, B.expect (φ k) = τ k)
    (bounded : ∀ᵐ z ∂B.toMeasure, score w φ z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ B.toMeasure)).real
      {z | w.expect τ ∈
        Set.Icc (average w φ N z - radius ((‖U - L‖₊ / 2) ^ 2 / N) α)
          (average w φ N z + radius ((‖U - L‖₊ / 2) ^ 2 / N) α)} := by
  have hs := average_subGaussian w B φ hN L U bounded
  rw [score_expect w B φ τ h] at hs
  exact coverage_ge (measurable_of_finite _) hs hα hα'

/-- Enlarging the pointwise interval by the weighted cell bias bound covers the
target even when the supplied cell expectation identities hold only approximately. -/
theorem coverage_with_bias (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ δ : K → ℝ) {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (h : ∀ k, |B.expect (φ k) - τ k| ≤ δ k)
    (bounded : ∀ᵐ z ∂B.toMeasure, score w φ z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ B.toMeasure)).real
      {z | w.expect τ ∈
        Set.Icc (average w φ N z - (radius ((‖U - L‖₊ / 2) ^ 2 / N) α + w.expect δ))
          (average w φ N z + (radius ((‖U - L‖₊ / 2) ^ 2 / N) α + w.expect δ))} := by
  have hc := coverage_ge (measurable_of_finite _)
    (average_subGaussian w B φ hN L U bounded) hα hα'
  have hb := abs_le.mp (score_bias_le w B φ τ δ h)
  refine hc.trans (measureReal_mono ?_ (by finiteness))
  intro z hz
  change _ ≤ B.expect (score w φ) ∧ B.expect (score w φ) ≤ _ at hz
  change _ ≤ w.expect τ ∧ w.expect τ ≤ _
  constructor <;> linarith [hz.1, hz.2, hb.1, hb.2]

end MathEconLib.Examples.Econometrics.StaggeredDiD.Weighted
