/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.LawCertaintyEquivalent
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Certainty equivalents for CARA utility and Gaussian wealth

For exponential utility `u(w) = -exp(-γw)` with `γ > 0` and Gaussian wealth with mean `m`
and variance `v`, the certainty equivalent is `m - γv/2` and the risk premium is `γv/2`.
At unit risk aversion and standard normal wealth the values are `-1/2` and `1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathEconLib.Decision.CARAGaussianExamples

/-- Exponential utility with coefficient `γ` of absolute risk aversion. -/
noncomputable def caraUtility (γ w : ℝ) : ℝ := -Real.exp (-γ * w)

/-- The Gaussian probability law with mean `m` and variance `v`. -/
noncomputable abbrev gaussianLaw (m : ℝ) (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal m v, inferInstance⟩

private theorem strictMono_caraUtility {γ : ℝ} (hγ : 0 < γ) : StrictMono (caraUtility γ) := by
  intro x y hxy
  exact neg_lt_neg (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hγ)))

private theorem integral_caraUtility_gaussian (γ m : ℝ) (v : ℝ≥0) :
    (∫ w, caraUtility γ w ∂(gaussianLaw m v : Measure ℝ)) =
      caraUtility γ (m - γ * (v : ℝ) / 2) := by
  change (∫ w, -Real.exp (-γ * w) ∂gaussianReal m v) =
    -Real.exp (-γ * (m - γ * (v : ℝ) / 2))
  rw [integral_neg]
  change -mgf (fun w : ℝ ↦ w) (gaussianReal m v) (-γ) =
    -Real.exp (-γ * (m - γ * (v : ℝ) / 2))
  have hexponent : m * (-γ) + (v : ℝ) * (-γ) ^ 2 / 2 =
      -γ * (m - γ * (v : ℝ) / 2) := by ring
  rw [mgf_fun_id_gaussianReal]
  exact congrArg (fun t : ℝ ↦ -Real.exp t) hexponent

/-- For Gaussian wealth, the certainty equivalent under CARA utility is `m - γv/2`. -/
theorem gaussian_isLawCertaintyEquivalent {γ : ℝ} (hγ : 0 < γ) (m : ℝ) (v : ℝ≥0) :
    IsLawCertaintyEquivalent (caraUtility γ) univ (gaussianLaw m v) (m - γ * (v : ℝ) / 2) := by
  have hint : Integrable (caraUtility γ) (gaussianLaw m v : Measure ℝ) :=
    (integrable_exp_mul_gaussianReal (μ := m) (v := v) (-γ)).neg
  have hcont : Continuous (caraUtility γ) := by
    unfold caraUtility
    fun_prop
  obtain ⟨c, hc⟩ := exists_isLawCertaintyEquivalent_of_convex convex_univ hcont.continuousOn
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hint
  have hc' : c = m - γ * (v : ℝ) / 2 :=
    (strictMono_caraUtility hγ).injective (hc.2.2.trans (integral_caraUtility_gaussian γ m v))
  exact hc' ▸ hc

/-- The risk premium under CARA utility and Gaussian wealth is `γv/2`. -/
theorem gaussian_isLawRiskPremium {γ : ℝ} (hγ : 0 < γ) (m : ℝ) (v : ℝ≥0) :
    IsLawRiskPremium (caraUtility γ) univ (gaussianLaw m v) (γ * (v : ℝ) / 2) := by
  have hmean : Integrable id (gaussianLaw m v : Measure ℝ) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := m) (v := v) 1)
  have h := (gaussian_isLawCertaintyEquivalent hγ m v).isLawRiskPremium hmean
  change IsLawRiskPremium (caraUtility γ) univ (gaussianLaw m v)
    ((∫ w, w ∂gaussianReal m v) - (m - γ * (v : ℝ) / 2)) at h
  rw [integral_id_gaussianReal, show m - (m - γ * (v : ℝ) / 2) = γ * (v : ℝ) / 2 by ring] at h
  exact h

/-- With unit risk aversion, standard normal wealth has certainty equivalent `-1/2`
and risk premium `1/2`. -/
theorem standardNormal_cara :
    IsLawCertaintyEquivalent (caraUtility 1) univ (gaussianLaw 0 1) (-1 / 2) ∧
      IsLawRiskPremium (caraUtility 1) univ (gaussianLaw 0 1) (1 / 2) := by
  constructor
  · convert gaussian_isLawCertaintyEquivalent (show (0 : ℝ) < 1 by norm_num) 0 1 using 1
    norm_num
  · convert gaussian_isLawRiskPremium (show (0 : ℝ) < 1 by norm_num) 0 1 using 1
    norm_num

end MathEconLib.Decision.CARAGaussianExamples
