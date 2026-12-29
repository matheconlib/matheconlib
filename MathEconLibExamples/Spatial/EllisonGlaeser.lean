/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.Spatial.Dartboard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected concentration and the Ellison–Glaeser index

The regional probabilities may depend on an arbitrary common shock. Equations (2) and
(3) restrict only their first two marginal moments. Averaging the cluster calculation
gives Proposition 1 and explains both adjustments in equation (5). The unadjusted moment
holds even with a single plant or region. Unbiasedness needs dispersion on both margins.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, Sections II–III.
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MeasureTheory MathEconLib.Probability MathEconLib.Spatial.EllisonGlaeser

namespace MathEconLibExamples.EllisonGlaeser

variable {Ω P R C W : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype R]
  [Fintype C] [Fintype W] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Ω → FinDist R} {x : FinDist R} {a s : ℝ}

/-- The location law averages to the aggregate shares. Its variance in each region
is a common fraction `a` of the variance of a single location indicator. -/
structure NaturalAdvantage (μ : Measure Ω) (p : Ω → FinDist R) (x : FinDist R) (a : ℝ) : Prop where
  /-- Measurability of each regional probability. -/
  measurable : ∀ i, Measurable fun ω ↦ p ω i
  /-- Equation (2). -/
  mean : ∀ i, ∫ ω, p ω i ∂μ = x i
  /-- Equation (3). -/
  variance : ∀ i, ∫ ω, (p ω i - x i) ^ 2 ∂μ = a * x i * (1 - x i)

/-- Combined strength of natural advantages and spillovers. -/
def combined (a s : ℝ) : ℝ := a + s - a * s

private lemma region (h : NaturalAdvantage μ p x a) (i : R) (b : ℝ) :
    Integrable (fun ω ↦ (p ω i - x i) ^ 2 + p ω i * (1 - p ω i) * b) μ ∧
    (∫ ω, (p ω i - x i) ^ 2 + p ω i * (1 - p ω i) * b ∂μ) =
      x i * (1 - x i) * (a + (1 - a) * b) := by
  have hi : Integrable (fun ω ↦ p ω i) μ := by
    refine Integrable.of_bound (h.measurable i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ p ω i from (p ω).nonneg i)]
    exact (p ω).pmf_le_one i
  have hv : Integrable (fun ω ↦ (p ω i - x i) ^ 2) μ := by
    refine Integrable.of_bound (((h.measurable i).sub measurable_const).pow_const 2
      |>.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h₁ : p ω i - x i ≤ 1 := sub_le_self _ (x.nonneg i) |>.trans ((p ω).pmf_le_one i)
    have h₂ : -1 ≤ p ω i - x i := by
      simpa only [zero_sub] using sub_le_sub (show 0 ≤ p ω i from (p ω).nonneg i)
        (show x i ≤ 1 from x.pmf_le_one i)
    nlinarith
  have he (y : ℝ) : (y - x i) ^ 2 + y * (1 - y) * b =
      (y - x i) ^ 2 * (1 - b) + y * ((1 - 2 * x i) * b) + x i ^ 2 * b := by ring
  simp_rw [he]
  have ht : Integrable (fun ω ↦ (p ω i - x i) ^ 2 * (1 - b) +
      p ω i * ((1 - 2 * x i) * b)) μ :=
    (hv.mul_const (1 - b)).add (hi.mul_const ((1 - 2 * x i) * b))
  refine ⟨ht.add (integrable_const _), ?_⟩
  rw [integral_add ht (integrable_const _),
    integral_add (hv.mul_const _) (hi.mul_const _), integral_mul_const, integral_mul_const,
    h.variance, h.mean, integral_const, probReal_univ, one_smul]
  ring

variable [DecidableEq R] [DecidableEq C] {law : FinDist W} {cluster : W → P → C}

/-- Proposition 1, with integrability of the conditional statistic. -/
theorem expected_raw (h : NaturalAdvantage μ p x a) (links : LinkedWith law cluster s)
    (z : FinDist P) :
    Integrable (fun ω ↦ draw law cluster (p ω) (fun v ↦ raw x (z.map v))) μ ∧
    (∫ ω, draw law cluster (p ω) (fun v ↦ raw x (z.map v)) ∂μ) =
      (1 - x.herfindahl) * (combined a s + (1 - combined a s) * z.herfindahl) := by
  simp_rw [draw_raw law cluster links]
  let b := s + (1 - s) * z.herfindahl
  have hi := fun i (_ : i ∈ Finset.univ) ↦ (region h i b).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [fun i ↦ (region h i b).2]
  rw [← Finset.sum_mul, FinDist.sum_mul_one_sub_eq_one_sub_herfindahl]
  unfold combined b
  ring

/-- Equation (5) is unbiased for the combined effect, even with unequal plant sizes. -/
theorem unbiased (h : NaturalAdvantage μ p x a) (links : LinkedWith law cluster s)
    (z : FinDist P) (hx : x.herfindahl < 1) (hz : z.herfindahl < 1) :
    (∫ ω, draw law cluster (p ω) (ofLocations x z) ∂μ) = combined a s := by
  obtain ⟨hi, he⟩ := expected_raw h links z
  simp_rw [draw_index]
  rw [integral_div, integral_sub hi (integrable_const _), he, integral_const, probReal_univ,
    one_smul, div_eq_iff (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz)).ne']
  ring

end MathEconLibExamples.EllisonGlaeser
