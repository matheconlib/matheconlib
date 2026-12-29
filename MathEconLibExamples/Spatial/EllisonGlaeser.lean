/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.Spatial.Dartboard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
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

/-- Averaging over natural advantages for any fixed partition law. The marginal
moment assumptions suffice because the statistic is a sum of regional terms. -/
theorem expected_raw_partition (h : NaturalAdvantage μ p x a)
    (law : FinDist W) (cluster : W → P → C) (z : FinDist P) :
    Integrable (fun ω ↦ draw law cluster (p ω) (fun v ↦ raw x (z.map v))) μ ∧
    (∫ ω, draw law cluster (p ω) (fun v ↦ raw x (z.map v)) ∂μ) =
      (1 - x.herfindahl) *
        (a + (1 - a) * law.expect (fun w ↦ (z.map (cluster w)).herfindahl)) := by
  let b := law.expect (fun w ↦ (z.map (cluster w)).herfindahl)
  have eq (ω : Ω) : draw law cluster (p ω) (fun v ↦ raw x (z.map v)) =
      ∑ i, ((p ω i - x i) ^ 2 + p ω i * (1 - p ω i) * b) := by
    rw [partition_mean, Finset.sum_add_distrib, ← Finset.sum_mul,
      FinDist.sum_mul_one_sub_eq_one_sub_herfindahl]
    rfl
  simp_rw [eq]
  have hi := fun i (_ : i ∈ Finset.univ) ↦ (region h i b).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [fun i ↦ (region h i b).2]
  rw [← Finset.sum_mul, FinDist.sum_mul_one_sub_eq_one_sub_herfindahl]

/-- Proposition 1 specializes the partition result to a common pair probability. -/
theorem expected_raw (h : NaturalAdvantage μ p x a) (links : LinkedWith law cluster s)
    (z : FinDist P) :
    Integrable (fun ω ↦ draw law cluster (p ω) (fun v ↦ raw x (z.map v))) μ ∧
    (∫ ω, draw law cluster (p ω) (fun v ↦ raw x (z.map v)) ∂μ) =
      (1 - x.herfindahl) * (combined a s + (1 - combined a s) * z.herfindahl) := by
  obtain ⟨hi, he⟩ := expected_raw_partition h law cluster z
  refine ⟨hi, ?_⟩
  rw [he, expected_cluster_herfindahl links]
  unfold combined
  ring

/-- With unequal link probabilities the index recovers the probability weighted
by pairs of jobs in distinct plants, combined with natural advantages as before.
The partition law remains independent of regional advantages. -/
theorem partition_unbiased (h : NaturalAdvantage μ p x a)
    (law : FinDist W) (cluster : W → P → C) (z : FinDist P)
    (hx : x.herfindahl < 1) (hz : z.herfindahl < 1) :
    (∫ ω, draw law cluster (p ω) (ofLocations x z) ∂μ) =
      combined a (effectiveLink law cluster z) := by
  obtain ⟨hi, he⟩ := expected_raw_partition h law cluster z
  simp_rw [draw_index]
  rw [integral_div, integral_sub hi (integrable_const _), he, integral_const, probReal_univ,
    one_smul, effectiveLink, combined]
  have hx' := (sub_pos.mpr hx).ne'
  have hz' := (sub_pos.mpr hz).ne'
  field_simp
  ring

/-- Equation (5) is unbiased for the combined effect, even with unequal plant sizes. -/
theorem unbiased (h : NaturalAdvantage μ p x a) (links : LinkedWith law cluster s)
    (z : FinDist P) (hx : x.herfindahl < 1) (hz : z.herfindahl < 1) :
    (∫ ω, draw law cluster (p ω) (ofLocations x z) ∂μ) = combined a s := by
  rw [partition_unbiased h law cluster z hx hz, effectiveLink_eq_of_linkedWith links z hz]

end MathEconLibExamples.EllisonGlaeser
