/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Confidence intervals from a sub-Gaussian error bound

These lemmas invert two one-sided Chernoff bounds. The sub-Gaussian bound for the
estimation error is an explicit premise. Each application establishes the bound
under its own sampling law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

/-- The two-sided confidence radius for sub-Gaussian variance proxy `v`. -/
noncomputable def radius (v : ℝ≥0) (α : ℝ) : ℝ :=
  Real.sqrt (2 * (v : ℝ) * Real.log (2 / α))

/-- The probability that the estimation error exceeds the confidence radius is at
most `α`, provided the centered error has the stated sub-Gaussian MGF bound. -/
theorem noncoverage_le {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {X : Ξ → ℝ} {θ : ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF (fun z ↦ X z - θ) v μ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    μ.real {z | radius v α < |X z - θ|} ≤ α := by
  have hr : 0 ≤ radius v α := Real.sqrt_nonneg _
  by_cases hv : v = 0
  · subst v
    have hz := h.ae_eq_zero_of_hasSubgaussianMGF_zero
    have he : {z | radius 0 α < |X z - θ|} =ᵐ[μ] (∅ : Set Ξ) := by
      filter_upwards [hz] with z hz
      simp only [Pi.zero_apply] at hz
      simp [hz, radius]
    rw [measureReal_congr he]
    simpa using hα.le
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by
    rw [le_div_iff₀ hα]
    linarith)
  have hr2 : (radius v α) ^ 2 = 2 * (v : ℝ) * Real.log (2 / α) :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(radius v α) ^ 2 / (2 * (v : ℝ))) = α / 2 := by
    rw [hr2]
    have he : -(2 * (v : ℝ) * Real.log (2 / α)) / (2 * (v : ℝ)) =
        -Real.log (2 / α) := by field_simp
    rw [he, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hright := h.measure_ge_le hr
  have hleft := h.neg.measure_ge_le hr
  rw [hexp] at hright hleft
  calc
    μ.real {z | radius v α < |X z - θ|} ≤
        μ.real ({z | radius v α ≤ X z - θ} ∪
          {z | radius v α ≤ -(X z - θ)}) := by
      refine measureReal_mono ?_ (by finiteness)
      intro z hz
      change radius v α < |X z - θ| at hz
      rcases (lt_abs.mp hz) with hz | hz
      · exact Or.inl hz.le
      · exact Or.inr hz.le
    _ ≤ μ.real {z | radius v α ≤ X z - θ} +
        μ.real {z | radius v α ≤ -(X z - θ)} := measureReal_union_le _ _
    _ ≤ α := by simp only [Pi.neg_apply] at hleft; linarith

/-- The closed interval centered at `X` covers `θ` with probability at least `1 - α`.
Measurability permits subtracting the noncoverage probability from one. -/
theorem coverage_ge {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {X : Ξ → ℝ} {θ : ℝ} {v : ℝ≥0}
    (hm : Measurable X) (h : HasSubgaussianMGF (fun z ↦ X z - θ) v μ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ μ.real {z | θ ∈ Set.Icc (X z - radius v α) (X z + radius v α)} := by
  have he : {z | θ ∈ Set.Icc (X z - radius v α) (X z + radius v α)} =
      {z | radius v α < |X z - θ|}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_compl_iff, not_lt, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm' : MeasurableSet {z | radius v α < |X z - θ|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.sub_const θ))
  rw [he, measureReal_compl hm', probReal_univ]
  linarith [noncoverage_le h hα hα']

end MathEconLib.Examples.Econometrics.StaggeredDiD
