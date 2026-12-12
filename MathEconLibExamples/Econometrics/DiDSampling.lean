/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Weighted independent finite samples

Under the product of finite sampling laws, weighted bounded observations have a
centered sub-Gaussian MGF bound. Their integral is the weighted sum of the finite
expectations. Applications must justify both the product sampling law and the
almost-sure bounds for their sampling process.
-/

@[expose] public section

open BigOperators MeasureTheory ProbabilityTheory
open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω ι : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype ι]

/-- Independent bounded observations satisfy the weighted Hoeffding MGF bound. -/
theorem weighted_subGaussian (law : ι → FinDist Ω) (f : ι → Ω → ℝ) (w : ι → ℝ)
    (lo hi : ι → ℝ)
    (bounded : ∀ i, ∀ᵐ x ∂(law i).toMeasure, f i x ∈ Set.Icc (lo i) (hi i)) :
    HasSubgaussianMGF
      (fun z : ι → Ω ↦ (∑ i, w i * f i (z i)) - ∑ i, w i * (law i).expect (f i))
      (∑ i, ‖w i‖₊ ^ 2 * (‖hi i - lo i‖₊ / 2) ^ 2)
      (Measure.pi (fun i ↦ (law i).toMeasure)) := by
  have hsingle (i : ι) :
      HasSubgaussianMGF (fun x ↦ w i * (f i x - (law i).expect (f i)))
        (‖w i‖₊ ^ 2 * (‖hi i - lo i‖₊ / 2) ^ 2) (law i).toMeasure := by
    have h := (hasSubgaussianMGF_of_mem_Icc
      (measurable_of_finite (f i)).aemeasurable (bounded i)).const_mul (w i)
    rw [← (law i).expect_eq_integral (f i)] at h
    convert h using 1
    congr 1
    apply Subtype.ext
    simp [Real.norm_eq_abs, sq_abs]
  have hindep := iIndepFun_pi (μ := fun i ↦ (law i).toMeasure)
    (X := fun i x ↦ w i * (f i x - (law i).expect (f i)))
    (fun i ↦ (measurable_of_finite _).aemeasurable)
  have hproduct (i : ι) :
      HasSubgaussianMGF (fun z : ι → Ω ↦ w i * (f i (z i) - (law i).expect (f i)))
        (‖w i‖₊ ^ 2 * (‖hi i - lo i‖₊ / 2) ^ 2)
        (Measure.pi (fun i ↦ (law i).toMeasure)) := by
    have h := hsingle i
    rw [← (measurePreserving_eval (fun i ↦ (law i).toMeasure) i).map_eq] at h
    exact HasSubgaussianMGF.of_map
      (Y := fun z : ι → Ω ↦ z i)
      (X := fun x ↦ w i * (f i x - (law i).expect (f i)))
      (measurable_pi_apply i).aemeasurable h
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep
    (s := Finset.univ) (fun i _ ↦ hproduct i)
  simpa only [mul_sub, Finset.sum_sub_distrib] using hsum

/-- The weighted sample integral equals the weighted finite expectations. -/
theorem weighted_integral (law : ι → FinDist Ω) (f : ι → Ω → ℝ) (w : ι → ℝ) :
    (∫ z : ι → Ω, (∑ i, w i * f i (z i)) ∂Measure.pi (fun i ↦ (law i).toMeasure)) =
      ∑ i, w i * (law i).expect (f i) := by
  have hi (i : ι) : Integrable (fun z : ι → Ω ↦ f i (z i))
      (Measure.pi (fun i ↦ (law i).toMeasure)) :=
    (measurePreserving_eval (fun i ↦ (law i).toMeasure) i).integrable_comp_of_integrable
      ((law i).integrable_toMeasure (f i))
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (w i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, (law i).expect_eq_integral]
  congr 1
  rw [← (measurePreserving_eval (fun i ↦ (law i).toMeasure) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite (f i)).aestronglyMeasurable]

end MathEconLib.Examples.Econometrics.StaggeredDiD
