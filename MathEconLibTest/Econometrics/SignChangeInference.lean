/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples.Econometrics.SignChangeInference
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-!
# Checks for inference with few clusters

The checks cover normal estimates with a different variance in each cluster, the number of
clusters needed at the 5% level, dependent errors that share a random magnitude, the formula for
the p-value, and a law with symmetric estimates for which the test fails.
-/

-- This module only contains `example`s and private lemmas, which are never public.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Set
open MathEconLib.Examples.Econometrics.SignChangeInference
open scoped ENNReal NNReal

namespace MathEconLibTest.Econometrics.SignChangeInference

/-- Six independent normal estimates with arbitrary unknown variances, possibly zero. The region
covers the effect with probability at least 95% and is always bounded. -/
example (θ : ℝ) (v : Fin 6 → ℝ≥0) :
    (Measure.pi fun j ↦ gaussianReal θ (v j)).real {x | θ ∉ region 0.05 x} ≤ 0.05 ∧
      ∀ x : Fin 6 → ℝ, Bornology.IsBounded (region 0.05 x) := by
  refine ⟨measure_pi_notMem_region_le _ θ (fun j ↦ ?_) (by norm_num), fun x ↦ ?_⟩
  · rw [gaussianReal_map_const_sub]
    ring_nf
  · exact (Metric.isBounded_Icc _ _).subset (region_subset_Icc (by norm_num) x)

/-- With six clusters at the 5% level, the region is the closed range of the estimates. -/
example (x : Fin 6 → ℝ) : region 0.05 x = Icc (⨅ j, x j) (⨆ j, x j) :=
  region_eq_Icc (by norm_num) (by norm_num) x

/-- Five clusters never reject any value at the 5% level. -/
example (x : Fin 5 → ℝ) : region 0.05 x = univ := region_eq_univ (by norm_num) x

/-- Independence is not necessary. The errors are independent symmetric draws multiplied by a common
random magnitude, so they are generally dependent, but their joint law is sign-invariant. -/
example {I : Type*} [Fintype I] (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (ν : I → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, (ν j).map (fun e ↦ -e) = ν j) (θ : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    ((ρ.prod (Measure.pi ν)).map fun p j ↦ θ + p.1 * p.2 j).real {x | θ ∉ region α x} ≤ α := by
  have hm : Measurable fun (p : ℝ × (I → ℝ)) j ↦ θ + p.1 * p.2 j := by fun_prop
  have : IsProbabilityMeasure ((ρ.prod (Measure.pi ν)).map fun p j ↦ θ + p.1 * p.2 j) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have := smulInvariantMeasure_pi ν hν
  have : SMulInvariantMeasure (I → ℤˣ) (I → ℝ)
      (((ρ.prod (Measure.pi ν)).map fun p j ↦ θ + p.1 * p.2 j).map fun x j ↦ x j - θ) := by
    rw [Measure.map_map (by fun_prop) hm]
    set r : ℝ × (I → ℝ) → I → ℝ := (fun x j ↦ x j - θ) ∘ fun p j ↦ θ + p.1 * p.2 j
    have hr : Measurable r := by fun_prop
    refine ⟨fun g s hs ↦ ?_⟩
    have hp := (MeasurePreserving.id ρ).prod (measurePreserving_smul g (Measure.pi ν))
    have hg := measurable_const_smul (α := I → ℝ) g
    rw [Measure.map_apply hr (hg hs), Measure.map_apply hr hs,
      ← hp.measure_preimage (hr hs).nullMeasurableSet]
    congr 1
    ext p
    have : g • r p = r (Prod.map id (g • ·) p) := by
      ext j
      rcases Int.units_eq_one_or (g j) with h | h <;> simp [r, h, Units.smul_def]
    simp [this]
  exact measure_notMem_region_le _ θ hα

open Finset in
/-- Below the mean of the estimates, the p-value counts subsets by the sum of their errors. -/
example {I : Type*} [Fintype I] {x : I → ℝ} {t : ℝ} (h : 0 < ∑ j, (x j - t)) :
    pValue x t = 2 * #{A : Finset I | ∑ j ∈ A, (x j - t) ≤ 0} / 2 ^ Fintype.card I :=
  pValue_eq_of_sum_pos h

open Finset in
/-- A nonempty subset has errors with a sum of at most zero exactly when its average estimate is at
most `t`. -/
example {I : Type*} (x : I → ℝ) (t : ℝ) {A : Finset I} (hA : A.Nonempty) :
    ∑ j ∈ A, (x j - t) ≤ 0 ↔ (∑ j ∈ A, x j) / #A ≤ t := by
  rw [div_le_iff₀ (by exact_mod_cast hA.card_pos), sum_sub_distrib, sum_const, nsmul_eq_mul,
    sub_nonpos, mul_comm]

/-- Two clusters that always have the same sign. -/
private noncomputable def commonSign : Measure (Fin 2 → ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ ↦ -1)

/-- Symmetry of each estimate is not enough. The law `commonSign` does not change when all signs are
changed together, and each estimate is symmetric around zero. But the region at `α = 1 / 2` misses
zero with probability one, because the law changes when one sign is changed alone. -/
example : commonSign.map (fun x ↦ -x) = commonSign ∧
    commonSign.real {x | (0 : ℝ) ∉ region (1 / 2) x} = 1 := by
  constructor
  · rw [commonSign, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop), add_comm]
    · simp [Pi.neg_def]
    all_goals exact measurable_neg.aemeasurable
  · have h (x : Fin 2 → ℝ) (hx : (∀ j, 0 < x j) ∨ ∀ j, x j < 0) : (0 : ℝ) ∉ region (1 / 2) x := by
      rw [region, mem_ofPred_eq, pValue_eq_of_forall_pos hx]
      norm_num
    have h₁ := h (fun _ ↦ 1) (by simp)
    have h₂ := h (fun _ ↦ -1) (by simp)
    simp only [commonSign, measureReal_def, add_apply, smul_apply,
      Measure.dirac_apply, indicator, mem_ofPred_eq, h₁, h₂]
    simp [ENNReal.inv_two_add_inv_two]

end MathEconLibTest.Econometrics.SignChangeInference
