/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDSampling
public import MathEconLibExamples.Econometrics.DiDConfidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

variable {K Ξ : Type*} [Fintype K]

/-- The fixed convex aggregate of cell scores in one block. -/
noncomputable def score (w : FinDist K) (φ : K → Ξ → ℝ) (z : Ξ) : ℝ :=
  w.expect (fun k ↦ φ k z)

/-- Average the aggregate scores from `N` sampling blocks. -/
noncomputable def average (w : FinDist K) (φ : K → Ξ → ℝ) (N : ℕ)
    (z : Fin N → Ξ) : ℝ :=
  ∑ i, (1 / (N : ℝ)) * score w φ (z i)

/-- Common cell bounds also bound their fixed convex aggregate. -/
theorem score_mem_Icc (w : FinDist K) (φ : K → Ξ → ℝ) (z : Ξ) (L U : ℝ)
    (bounded : ∀ k, φ k z ∈ Set.Icc L U) : score w φ z ∈ Set.Icc L U := by
  unfold score
  constructor
  · simpa only [FinDist.expect_const] using
      w.expect_mono (fun _ ↦ L) _ (fun k ↦ (bounded k).1)
  · simpa only [FinDist.expect_const] using
      w.expect_mono _ (fun _ ↦ U) (fun k ↦ (bounded k).2)

variable [Fintype Ξ]

/-- Cell expectation identities pass to their fixed weighted target without any
independence assumption within the block. -/
theorem score_expect (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ : K → ℝ) (h : ∀ k, B.expect (φ k) = τ k) :
    B.expect (score w φ) = w.expect τ := by
  have swap : B.expect (score w φ) = w.expect (fun k ↦ B.expect (φ k)) := by
    simp only [score, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [swap]
  simp only [h]

/-- Cell-specific bias bounds pass to the aggregate with the same fixed weights. -/
theorem score_bias_le (w : FinDist K) (B : FinDist Ξ) (φ : K → Ξ → ℝ)
    (τ δ : K → ℝ) (h : ∀ k, |B.expect (φ k) - τ k| ≤ δ k) :
    |B.expect (score w φ) - w.expect τ| ≤ w.expect δ := by
  rw [score_expect w B φ (fun k ↦ B.expect (φ k)) (fun _ ↦ rfl)]
  have hlo := w.expect_mono (fun k ↦ τ k - δ k) (fun k ↦ B.expect (φ k))
    (fun k ↦ by have hk := (abs_le.mp (h k)).1; linarith)
  have hhi := w.expect_mono (fun k ↦ B.expect (φ k)) (fun k ↦ τ k + δ k)
    (fun k ↦ by have hk := (abs_le.mp (h k)).2; linarith)
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hlo hhi ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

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
