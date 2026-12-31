/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.PropensityPooling
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-! # Simpson reversal under pooling, with positive treatment effect in both strata. -/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.CausalInference.PotentialResponse

namespace MathEconLibTest.CausalInference.PropensityPooling

/-- Equal population shares. -/
def law : FinDist (Fin 2) := FinDist.uniform

/-- Higher propensity in the low-baseline stratum. -/
def propensity (i : Fin 2) : unitInterval :=
  if i = 0 then ⟨3/4, by norm_num⟩ else ⟨1/4, by norm_num⟩

/-- Treatment increases every individual's numerical outcome by exactly one. -/
def response : MathEconLib.CausalInference.PotentialResponse Bool (Fin 2) ℝ :=
  fun b i ↦ 10 * i.val + if b then 1 else 0

/-- Population average effect is one. -/
theorem true_effect :
    law.expect (fun i ↦ response true i - response false i) = 1 := by
  simp [law, FinDist.expect, response, smul_eq_mul]

/-- Actual treated population mass is one half. -/
theorem mean_propensity : law.expect (fun i ↦ (propensity i : ℝ)) = 1/2 := by
  simp [law, FinDist.expect, Fin.sum_univ_two, propensity, smul_eq_mul]
  norm_num

/-- The observed pooled treatment arm mean is 3.5. -/
theorem treated_mean : observedArmMean law propensity response true = 7/2 := by
  have h := treated_weighted_mean law propensity response
  rw [mean_propensity] at h
  have hn : law.expect (fun i ↦ (propensity i : ℝ) * response true i) = 7/4 := by
    simp [law, FinDist.expect, Fin.sum_univ_two, response, propensity, smul_eq_mul]
    norm_num
  linarith [h, hn]

/-- The observed pooled control arm mean is 7.5. -/
theorem control_mean : observedArmMean law propensity response false = 15/2 := by
  have h := control_weighted_mean law propensity response
  rw [mean_propensity] at h
  have hn : law.expect (fun i ↦ (1 - (propensity i : ℝ)) * response false i) = 15/4 := by
    simp [law, FinDist.expect, Fin.sum_univ_two, response, propensity, smul_eq_mul]
    norm_num
  linarith [h, hn]

/-- Pooling reverses the sign, despite the same positive effect in every stratum. -/
theorem pooled_reversal : armContrast law propensity response = -4 := by
  rw [armContrast, treated_mean, control_mean]
  norm_num

/-- Standardization on the original covariate removes the Simpson reversal. -/
theorem standardization_restores :
    (∑ j, law.probEvent {i | id i = j} *
      armContrast (law.conditionalOnOrSelf {i | id i = j}) (propensity ∘ id) response) = 1 := by
  have h0 : ∀ j, 0 < (propensity j : ℝ) := by
    intro j
    fin_cases j <;> norm_num [propensity]
  have h1 : ∀ j, (propensity j : ℝ) < 1 := by
    intro j
    fin_cases j <;> norm_num [propensity]
  exact (standardized_contrast law id propensity response h0 h1).trans true_effect

end MathEconLibTest.CausalInference.PropensityPooling

