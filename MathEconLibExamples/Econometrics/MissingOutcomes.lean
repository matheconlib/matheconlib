/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Econometrics.Adjustment.AugmentedMean
public import MathEconLib.Econometrics.Adjustment.Propensity
import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubly robust adjustment for missing outcomes

The target is the full population mean. The source is the population measure restricted to
respondents, with its original mass. If the conditional outcome mean given the covariates agrees
between respondents and the population, and response has positive conditional probability `e`,
the inverse response weight is `1 / e`. The formula uses recorded outcomes only on the response
set. The result concerns fixed regressions and weights at the population level.

## References

* Joseph D. Y. Kang and Joseph L. Schafer (2007), *Demystifying Double Robustness: A Comparison of
  Alternative Strategies for Estimating a Population Mean from Incomplete Data*, Statistical
  Science 22(4), 523–539, §3.1, equation (8).
  [DOI: 10.1214/07-STS227](https://doi.org/10.1214/07-STS227).
* The error identity and density ratio specialize Tetsuya Kaji's adjustment results in #2203.
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.Adjustment MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.MissingOutcomes

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- The full-population fitted mean plus the weighted residual among respondents. -/
def adjusted (μ : Measure Ω) (S : Set Ω) (X : Ω → 𝒳) (Yobs : Ω → ℝ)
    (r w : 𝒳 → ℝ) : ℝ :=
  augmentedMean (μ.map X) (μ.restrict S) X Yobs r w

variable {μ : Measure Ω} {S : Set Ω} {X : Ω → 𝒳} {Y Yobs : Ω → ℝ} {m r w e : 𝒳 → ℝ}

local notation "κ" => μ.restrict S
local notation "P" => Measure.map X μ
local notation "Q" => Measure.map X κ
local notation "ℱ" => MeasurableSpace.comap X inferInstance

/-- Replacing recorded values outside the response set leaves the adjusted mean unchanged. -/
theorem adjusted_congr_ae {Yobs' : Ω → ℝ} (h : Yobs =ᵐ[κ] Yobs') :
    adjusted μ S X Yobs r w = adjusted μ S X Yobs' r w := by
  unfold adjusted augmentedMean
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- The full-population covariate law has inverse response probability as its density relative to
the covariate law of respondents with their original mass. -/
theorem respondent_densityRatio [IsFiniteMeasure μ] (hX : Measurable X) (hS : MeasurableSet S)
    (he : Measurable e) (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) :
    (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] fun x ↦ 1 / e x :=
  rnDeriv_map_map_restrict hX hS he response positive

variable [IsProbabilityMeasure μ]

/-- Under consistency on respondents, their observed conditional mean supplies the residual
orthogonality condition. -/
private theorem respondent_residual (hX : Measurable X) (consistent : Yobs =ᵐ[κ] Y)
    (hY : Integrable Y μ) (meanRespondents : κ[Y | ℱ] =ᵐ[κ] fun ω ↦ m (X ω))
    (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ) :
    ∫ ω, w (X ω) * (Yobs ω - m (X ω)) ∂κ = 0 :=
  integral_smul_sub_eq_zero hX (hY.restrict.congr consistent.symm)
    ((condExp_congr_ae consistent).trans meanRespondents) hw hwY

/-- The error is the respondent-law integral of the product of the weight error and the regression
error. The respondent law retains its original mass. -/
theorem adjusted_sub_mean (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) (consistent : Yobs =ᵐ[κ] Y)
    (hY : Integrable Y μ) (meanPopulation : μ[Y | ℱ] =ᵐ[μ] fun ω ↦ m (X ω))
    (meanRespondents : κ[Y | ℱ] =ᵐ[κ] fun ω ↦ m (X ω)) (hm : Integrable m P)
    (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x * (m x - r x)) Q) :
    adjusted μ S X Yobs r w - ∫ ω, Y ω ∂μ =
      ∫ x, (w x - 1 / e x) * (m x - r x) ∂Q := by
  have targetMean := integral_map_eq_integral_of_condExp hX meanPopulation hm.aestronglyMeasurable
  rw [← targetMean]
  exact augmentedMean_sub_of_absolutelyContinuous hX.aemeasurable
    (map_absolutelyContinuous_map_restrict hX hS he response positive)
    (respondent_densityRatio hX hS he response positive)
    (respondent_residual hX consistent hY meanRespondents hw hwY) hwY hm hr hwr

/-- The adjustment recovers the population mean if the weight or regression is correct at almost
every respondent covariate value. The correct component can vary across values. -/
theorem mean_eq_adjusted (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) (consistent : Yobs =ᵐ[κ] Y)
    (hY : Integrable Y μ) (meanPopulation : μ[Y | ℱ] =ᵐ[μ] fun ω ↦ m (X ω))
    (meanRespondents : κ[Y | ℱ] =ᵐ[κ] fun ω ↦ m (X ω)) (hm : Integrable m P)
    (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (correct : ∀ᵐ x ∂Q, w x = 1 / e x ∨ r x = m x) :
    ∫ ω, Y ω ∂μ = adjusted μ S X Yobs r w := by
  have targetMean := integral_map_eq_integral_of_condExp hX meanPopulation hm.aestronglyMeasurable
  rw [← targetMean]
  symm
  exact augmentedMean_eq hX.aemeasurable
    (map_absolutelyContinuous_map_restrict hX hS he response positive)
    (respondent_densityRatio hX hS he response positive)
    (respondent_residual hX consistent hY meanRespondents hw hwY) hwY hm hr correct

/-! ## Two strata with different response rates

Four units have equal mass. Units 0 and 1 are in the first stratum and both respond. Only unit 2
responds in the second stratum. The outcome is 1 in the first stratum and 3 in the second.
-/

private abbrev population : Measure (Fin 4) :=
  (FinDist.uniform : FinDist (Fin 4)).toMeasure

private def respondents : Set (Fin 4) := {i | i ≠ 3}

private def stratum (i : Fin 4) : Fin 2 := if i < 2 then 0 else 1

private def outcomeMean (s : Fin 2) : ℝ := if s = 0 then 1 else 3

private def responseRate (s : Fin 2) : ℝ := if s = 0 then 1 else 1 / 2

private def recorded (a : ℝ) (i : Fin 4) : ℝ :=
  if i ≠ 3 then outcomeMean (stratum i) else a

private theorem recorded_ae (a : ℝ) :
    recorded a =ᵐ[population.restrict respondents] fun i ↦ outcomeMean (stratum i) := by
  filter_upwards [ae_restrict_mem (show MeasurableSet respondents from .of_discrete)] with i hi
  have h : i ≠ 3 := hi
  simp [recorded, h]

private theorem population_integral (f : Fin 4 → ℝ) :
    ∫ i, f i ∂population = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [← FinDist.expect_eq_integral]
  norm_num [FinDist.expect_eq_sum,
    FinDist.pmf_eq_coe, Fin.sum_univ_succ]
  <;> ring

private theorem respondent_integral (f : Fin 4 → ℝ) :
    ∫ i in respondents, f i ∂population = (f 0 + f 1 + f 2) / 4 := by
  rw [← integral_indicator MeasurableSet.of_discrete, population_integral]
  norm_num [respondents, Set.indicator]

private theorem responseRate_spec :
    population[respondents.indicator 1 | MeasurableSpace.comap stratum inferInstance]
      =ᵐ[population] fun i ↦ responseRate (stratum i) := by
  have hX : Measurable stratum := .of_discrete
  have he : Measurable responseRate := .of_discrete
  have heX := he.stronglyMeasurable.comp_measurable (comap_measurable stratum)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le .of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ heX.aestronglyMeasurable).symm
  intro A hA _
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  rw [← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete, population_integral, population_integral]
  by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B <;>
    norm_num [Set.indicator, stratum, responseRate, respondents, h0, h1]

private theorem outcomeMean_spec (ν : Measure (Fin 4)) [IsFiniteMeasure ν] :
    ν[fun i ↦ outcomeMean (stratum i) | MeasurableSpace.comap stratum inferInstance]
      =ᵐ[ν] fun i ↦ outcomeMean (stratum i) := by
  have hX : Measurable stratum := .of_discrete
  have hm : Measurable outcomeMean := .of_discrete
  exact (condExp_of_stronglyMeasurable hX.comap_le
    (hm.stronglyMeasurable.comp_measurable (comap_measurable stratum)) .of_finite).eventuallyEq

-- The named theorem recovers 2 with inverse response weights and the zero regression.
example : adjusted population respondents stratum (recorded 0)
    0 (fun s ↦ 1 / responseRate s) = 2 := by
  have positive : ∀ᵐ i ∂population, 0 < responseRate (stratum i) :=
    .of_forall fun i ↦ by fin_cases i <;> norm_num [responseRate, stratum]
  have h := mean_eq_adjusted (m := outcomeMean) (r := 0) (w := fun s ↦ 1 / responseRate s)
    Measurable.of_discrete MeasurableSet.of_discrete Measurable.of_discrete responseRate_spec
    positive (recorded_ae 0) Integrable.of_finite (outcomeMean_spec population)
    (outcomeMean_spec (population.restrict respondents)) Integrable.of_finite Integrable.of_finite
    (Measurable.of_discrete : Measurable fun s ↦ 1 / responseRate s).aestronglyMeasurable
    Integrable.of_finite (.of_forall fun _ ↦ Or.inl rfl)
  rw [← h, population_integral]
  norm_num [stratum, outcomeMean]

-- Any placeholder at the nonrespondent gives the same observed-data adjustment.
example (a b : ℝ) (r w : Fin 2 → ℝ) :
    adjusted population respondents stratum (recorded a) r w =
      adjusted population respondents stratum (recorded b) r w :=
  adjusted_congr_ae ((recorded_ae a).trans (recorded_ae b).symm)

private theorem respondent_mass : population.real respondents = 3 / 4 := by
  rw [← setIntegral_one_eq_measureReal, respondent_integral]
  norm_num

-- A respondent average weights the strata differently from the full-population average.
example : (∫ i in respondents, outcomeMean (stratum i) ∂population) / population.real respondents =
    5 / 3 := by
  rw [respondent_integral, respondent_mass]
  norm_num [stratum, outcomeMean]

-- Normalizing the respondent law multiplies the correct weight by its original mass, 3/4.
example : augmentedMean (population.map stratum) (ProbabilityTheory.cond population respondents)
    stratum (recorded 0) 0 (fun s ↦ (3 / 4) / responseRate s) = 2 := by
  rw [augmentedMean, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, respondent_mass, respondent_integral]
  norm_num [stratum, outcomeMean, responseRate, recorded, smul_eq_mul]

-- Applying the normalized-law weights to the original restriction gives the wrong mean.
example : adjusted population respondents stratum (recorded 0)
    0 (fun s ↦ (3 / 4) / responseRate s) = 3 / 2 := by
  rw [adjusted, augmentedMean, respondent_integral]
  norm_num [stratum, outcomeMean, responseRate, recorded, smul_eq_mul]

end MathEconLib.Examples.Econometrics.MissingOutcomes
