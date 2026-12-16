/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.CHT.IntervalData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Whole-interval coverage at a fixed cutoff

The scaled sample criterion in the interval-data example of Chernozhukov, Hong and
Tamer defines a set of candidate means. At each fixed positive cutoff, the probability
that this set covers the whole population identified interval converges to the sublevel
probability of the joint Gaussian endpoint score. The two endpoint errors have a common
Gaussian law that may have singular covariance.

## References

Victor Chernozhukov, Han Hong and Elie Tamer (2007), *Estimation and Confidence
Regions for Parameter Sets in Econometric Models*, Econometrica 75(5), 1243–1284.
https://doi.org/10.1111/j.1468-0262.2007.00794.x
See §2.2, Example 1 in the authors' 2006 MIT working paper 06-18B.
https://hdl.handle.net/1721.1/63545
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.CHT.IntervalData

open Filter MeasureTheory ProbabilityTheory Set
open MathEconLib.Statistics.EmpiricalProcess
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Endpoints) (μ : Measure Ω)

/-- The event that every point in the population identified interval satisfies the
sample criterion at cutoff `c`, with the criterion scaled by the sample size. -/
def coverageEvent (n : ℕ) (c : ℝ) : Set Ω :=
  let m := ∫ z, X 0 z ∂μ
  {ω | ∀ θ ∈ Icc (m 0) (m 1),
    (n : ℝ) * criterion (avg X n ω 0) (avg X n ω 1) θ ≤ c}

private theorem mem_coverageEvent_iff_statistic_le {c : ℝ} (hc : 0 ≤ c)
    (hm : (∫ z, X 0 z ∂μ) 0 ≤ (∫ z, X 0 z ∂μ) 1) (n : ℕ) (ω : Ω) :
    ω ∈ coverageEvent X μ n c ↔ statistic X μ n ω ≤ c := by
  by_cases hn : n = 0
  · subst n
    simp [coverageEvent, statistic, hc]
  let m := ∫ z, X 0 z ∂μ
  let f := criterion (avg X n ω 0) (avg X n ω 1)
  have hf : Continuous f := by
    change Continuous (fun θ : ℝ ↦ criterion (avg X n ω 0) (avg X n ω 1) θ)
    unfold criterion
    fun_prop
  have hcompact : IsCompact (f '' Icc (m 0) (m 1)) := isCompact_Icc.image hf
  have hnonempty : (f '' Icc (m 0) (m 1)).Nonempty := (nonempty_Icc.mpr hm).image f
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (∀ θ ∈ Icc (m 0) (m 1), (n : ℝ) * f θ ≤ c) ↔
    (n : ℝ) * sSup (f '' Icc (m 0) (m 1)) ≤ c
  symm
  calc
    (n : ℝ) * sSup (f '' Icc (m 0) (m 1)) ≤ c ↔
        sSup (f '' Icc (m 0) (m 1)) ≤ c / n := (le_div_iff₀' hnpos).symm
    _ ↔ ∀ y ∈ f '' Icc (m 0) (m 1), y ≤ c / n :=
      csSup_le_iff hcompact.bddAbove hnonempty
    _ ↔ ∀ θ ∈ Icc (m 0) (m 1), (n : ℝ) * f θ ≤ c := by
      constructor
      · intro h θ hθ
        exact (le_div_iff₀' hnpos).mp (h _ ⟨θ, hθ, rfl⟩)
      · rintro h _ ⟨θ, hθ, rfl⟩
        exact (le_div_iff₀' hnpos).mpr (h θ hθ)

private theorem eq_sqrt_of_positive_part_sq {x c : ℝ} (hc : 0 < c)
    (h : max x 0 ^ 2 = c) : x = Real.sqrt c := by
  have hx : 0 < x := by
    by_contra! hx
    exact hc.ne (by simpa [max_eq_right hx] using h)
  rw [max_eq_left hx.le] at h
  rw [← h, Real.sqrt_sq hx.le]

private theorem coordinate_fiber_null {Q : ProbabilityMeasure Endpoints}
    (hp : ∀ L : Endpoints →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L)
    (j : Fin 2) {a : ℝ} (ha : a ≠ 0) :
    (Q : Measure Endpoints) {z | z j = a} = 0 := by
  let L : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj j
  change (Q : Measure Endpoints) (L ⁻¹' {a}) = 0
  rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton a)]
  have hmap : (Q : Measure Endpoints).map L =
      gaussianReal 0 (projectionVariance X μ L).toNNReal :=
    congrArg ProbabilityMeasure.toMeasure (hp L)
  rw [hmap]
  by_cases hv : (projectionVariance X μ L).toNNReal = 0
  · simp [hv, Ne.symm ha]
  · let := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
    exact measure_singleton a

/-- The Gaussian endpoint score has no atom at a positive level. -/
theorem limitScore_level_null {Q : ProbabilityMeasure Endpoints}
    (hp : ∀ L : Endpoints →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L)
    {c : ℝ} (hc : 0 < c) : (Q : Measure Endpoints) {z | limitScore z = c} = 0 := by
  have hsubset : {z : Endpoints | limitScore z = c} ⊆
      {z : Endpoints | z 0 = Real.sqrt c} ∪ {z : Endpoints | z 1 = -Real.sqrt c} := by
    intro z hz
    change max (max (z 0) 0 ^ 2) (max (-z 1) 0 ^ 2) = c at hz
    rcases le_total (max (z 0) 0 ^ 2) (max (-z 1) 0 ^ 2) with hle | hle
    · rw [max_eq_right hle] at hz
      exact Or.inr (neg_eq_iff_eq_neg.mp (eq_sqrt_of_positive_part_sq hc hz))
    · rw [max_eq_left hle] at hz
      exact Or.inl (eq_sqrt_of_positive_part_sq hc hz)
  apply measure_mono_null hsubset
  refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
  rw [coordinate_fiber_null X μ hp 0 (Real.sqrt_pos.2 hc).ne',
    coordinate_fiber_null X μ hp 1 (neg_ne_zero.mpr (Real.sqrt_pos.2 hc).ne'), add_zero]

/-- At each fixed positive cutoff, the probability of covering the entire population
identified interval converges to the probability that the Gaussian endpoint score
is at most that cutoff. Both readings share one Gaussian law, allowing dependent
endpoints and singular covariance. -/
theorem coverage_tendsto [IsProbabilityMeasure μ] (hLp : MemLp (X 0) 2 μ)
    (hi : iIndepFun X μ) (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ho : ∀ i, ∀ᵐ ω ∂μ, X i ω 0 ≤ X i ω 1) :
    ∃ Q : ProbabilityMeasure Endpoints, IsGaussian (Q : Measure Endpoints) ∧
      (∀ L : Endpoints →L[ℝ] ℝ, Q.map L = projectedGaussian X μ L) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ μ (coverageEvent X μ n c)) atTop
        (𝓝 ((Q : Measure Endpoints) {z | limitScore z ≤ c})) := by
  obtain ⟨Q, hGaussian, hp, hCLT⟩ := statistic_clt X μ hLp hi hd ho
  refine ⟨Q, hGaussian, hp, fun c hc ↦ ?_⟩
  have hX := hLp.integrable (by norm_num)
  have hm : (∫ z, X 0 z ∂μ) 0 ≤ (∫ z, X 0 z ∂μ) 1 := by
    let lower : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 0
    let upper : Endpoints →L[ℝ] ℝ := EuclideanSpace.proj 1
    change lower (∫ z, X 0 z ∂μ) ≤ upper (∫ z, X 0 z ∂μ)
    rw [← lower.integral_comp_comm hX, ← upper.integral_comp_comm hX]
    exact integral_mono_ae (lower.integrable_comp hX) (upper.integrable_comp hX) (ho 0)
  have hfrontier : (Q : Measure Endpoints).map limitScore (frontier (Iic c)) = 0 := by
    apply measure_mono_null (frontier_Iic_subset c)
    rw [Measure.map_apply_of_aemeasurable hCLT.aemeasurable_limit (measurableSet_singleton c)]
    exact limitScore_level_null X μ hp hc
  have hprob : Tendsto (fun n ↦ (μ.map (statistic X μ n)) (Iic c)) atTop
      (𝓝 ((Q : Measure Endpoints).map limitScore (Iic c))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hCLT.tendsto hfrontier
  rw [Measure.map_apply_of_aemeasurable hCLT.aemeasurable_limit measurableSet_Iic] at hprob
  refine hprob.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [Measure.map_apply_of_aemeasurable (hCLT.forall_aemeasurable n) measurableSet_Iic]
  congr 1
  ext ω
  exact (mem_coverageEvent_iff_statistic_le X μ hc.le hm n ω).symm

end MathEconLib.Examples.Econometrics.CHT.IntervalData
