/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Probability.FinDist.Measure
public import MathEconLibExamples.Econometrics.ObservationalATT.Population
import MathEconLibExamples.Econometrics.ObservationalATT.FiniteBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Observational adjustment for the effect on the treated

The four-unit example applies the identification theorem in `ObservationalATT.Population`.
Four equally likely units form two equal strata. Only unit 0 receives treatment. The
untreated outcomes are 1 and 3, and the treatment effects are 2 and 6. Thus the average
treatment effect on the treated (ATT) is 2 while the population average is 4.

The two ways to weight controls use different units. With original group masses the
weight is the treatment odds. With group laws normalized to probability one, the weight
is three times the odds. Treating everyone in stratum 0 instead removes its controls,
so changing their unobserved untreated outcome changes the ATT without changing the data.

## References

* Peng Ding, [A First Course in Causal Inference](https://arxiv.org/abs/2305.18793v2),
  Assumption 13.1 and Theorems 13.1–13.2.
* [StatLean's observational ATT formulas](https://github.com/StatLean/Stat-Lean/blob/b972a0814e305fc132179660e3b2f9f1bfaf5b92/StatLean/CausalInference/Observational/ATT.lean),
  especially `att_eq_sub_sum_cellMean` and `att_eq_sub_integral_odds_weight`.
* The numerical example follows #2168. The population error formula specializes the
  adjustment identity proposed by Tetsuya Kaji in #2141.
-/

@[expose] public noncomputable section

open MathEconLib.Adjustment MathEconLib.CausalInference MathEconLib.Probability MeasureTheory Set

namespace MathEconLib.Examples.Econometrics.ObservationalATT

/-- Each unit represents one quarter of the population. -/
def population : FinDist (Fin 4) := FinDist.uniform

/-- Units 0 and 1 are in stratum 0. Units 2 and 3 are in stratum 1. -/
def stratum (i : Fin 4) : Fin 2 := if i < 2 then 0 else 1

/-- Only unit 0 is treated. -/
def assigned (i : Fin 4) : Bool := decide (i = 0)

/-- The first stratum's untreated outcome is `a`, equal to 1 in the main example. -/
def response (a : ℝ) : PotentialResponse Bool (Fin 4) ℝ :=
  fun d i ↦ if stratum i = 0 then (if d then 3 else a) else (if d then 9 else 3)

/-- Outcomes under the observed assignment with baseline 1. -/
def observed : Fin 4 → ℝ := PotentialResponse.select (response 1) assigned

/-- Joint population mass of an assignment arm and a stratum. -/
def cellMass (D : Fin 4 → Bool) (d : Bool) (s : Fin 2) : ℝ :=
  population.probEvent {i | D i = d ∧ stratum i = s}

/-- One quarter of the population is treated and three quarters are controls. -/
theorem arm_mass (d : Bool) :
    population.probEvent {i | assigned i = d} = if d then 1 / 4 else 3 / 4 := by
  cases d <;> norm_num [population, assigned, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

/-- Treatment probability given the stratum. -/
def propensity (s : Fin 2) : ℝ := cellMass assigned true s / population.map stratum s

/-- The two strata have equal mass and treatment probabilities one half and zero. -/
theorem stratum_profile (s : Fin 2) :
    population.map stratum s = 1 / 2 ∧ propensity s = if s = 0 then 1 / 2 else 0 := by
  rw [propensity, FinDist.map_apply, Finset.sum_filter]
  fin_cases s <;> norm_num [cellMass, population, assigned, stratum,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

/-- Control support covers treated support. The second stratum has only controls. -/
theorem one_sided_overlap :
    (∀ s, 0 < cellMass assigned true s → 0 < cellMass assigned false s) ∧
      cellMass assigned true 1 = 0 ∧ 0 < cellMass assigned false 1 := by
  constructor
  · intro s
    fin_cases s <;> norm_num [cellMass, population, assigned, stratum,
      FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]
  · norm_num [cellMass, population, assigned, stratum, FinDist.probEvent_eq_sum_ite,
      Fin.sum_univ_succ]

/-- Average effect among the treated under assignment `D`, for positive treated mass.
The quotient takes value zero when nobody is treated. -/
def att (D : Fin 4 → Bool) (a : ℝ) : ℝ :=
  population.expect (fun i ↦ if D i then response a true i - response a false i else 0) /
    population.probEvent {i | D i = true}

/-- The finite average agrees with the restricted-integral formula for the ATT. -/
theorem att_eq_setIntegral (D : Fin 4 → Bool) (a : ℝ) :
    att D a = (∫ i in {i | D i = true}, response a true i - response a false i
      ∂population.toMeasure) / population.toMeasure.real {i | D i = true} := by
  rw [← integral_indicator MeasurableSet.of_discrete, ← FinDist.expect_eq_integral,
    FinDist.toMeasure_real_apply _ MeasurableSet.of_discrete]
  unfold att
  congr 2
  funext i
  simp [Set.indicator]

/-- The treated unit gains 2. The two strata together gain 4 on average. -/
theorem treatment_effects :
    att assigned 1 = 2 ∧ population.expect (response 1 true - response 1 false) = 4 := by
  norm_num [att, population, assigned, stratum, response, FinDist.expect_eq_sum,
    FinDist.pmf_eq_coe, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

/-! ### Adjustment with the original group masses -/

/-- The common untreated regression. -/
def regression (s : Fin 2) : ℝ := if s = 0 then 1 else 3

/-- Untreated outcomes equal the same regression in both arms, unit by unit. -/
theorem untreated_eq_regression (i : Fin 4) : response 1 false i = regression (stratum i) := by
  simp [response, regression]

/-- Treatment odds in the original population. -/
def odds (s : Fin 2) : ℝ := propensity s / (1 - propensity s)

/-- Odds equal the ratio of the original treated and control masses in each stratum. -/
theorem odds_eq (s : Fin 2) :
    odds s = cellMass assigned true s / cellMass assigned false s := by
  rw [odds, (stratum_profile s).2]
  fin_cases s <;> norm_num [cellMass, population, assigned, stratum,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

/-- Subtract the weighted control residual from the treated residual, then divide once by
the treated share. The candidate weight `w` can be signed. -/
def adjusted (r w : Fin 2 → ℝ) : ℝ :=
  population.expect (fun i ↦ if assigned i then observed i - r (stratum i)
    else -(w (stratum i) * (observed i - r (stratum i)))) /
      population.probEvent {i | assigned i = true}

private abbrev treated : Set (Fin 4) := {i | assigned i = true}

private theorem treated_mass_pos : 0 < population.toMeasure.real treated := by
  rw [FinDist.toMeasure_real_apply _ MeasurableSet.of_discrete]
  change 0 < population.probEvent {i | assigned i = true}
  norm_num [arm_mass]

private theorem control_covariate_mass (s : Fin 2) :
    ((population.toMeasure.restrict treatedᶜ).map stratum).real {s} =
      cellMass assigned false s := by
  rw [map_restrict_real_singleton]
  unfold cellMass
  congr 1
  ext i
  simp [treated]

private theorem propensity_condExp :
    population.toMeasure[treated.indicator 1 | MeasurableSpace.comap stratum inferInstance]
      =ᵐ[population.toMeasure] fun i ↦ propensity (stratum i) := by
  refine condExp_indicator_of_fiberMass population.toMeasure stratum treated propensity fun s ↦ ?_
  rw [map_restrict_real_singleton, map_real_singleton]
  change cellMass assigned true s = population.map stratum s * propensity s
  exact (mul_div_cancel₀ _ (by rw [(stratum_profile s).1]; norm_num)).symm

private theorem propensity_lt_one :
    ∀ᵐ i ∂population.toMeasure, propensity (stratum i) < 1 := by
  refine .of_forall fun i ↦ ?_
  rw [(stratum_profile (stratum i)).2]
  split <;> norm_num

private theorem untreated_condExp (ν : Measure (Fin 4)) [IsFiniteMeasure ν] :
    ν[response 1 false | MeasurableSpace.comap stratum inferInstance] =ᵐ[ν]
      fun i ↦ regression (stratum i) := by
  rw [show response 1 false = fun i ↦ regression (stratum i) from
    funext untreated_eq_regression]
  exact .of_eq (condExp_of_stronglyMeasurable (Measurable.of_discrete : Measurable stratum).comap_le
    ((Measurable.of_discrete : Measurable regression).stronglyMeasurable.comp_measurable
      (comap_measurable stratum)) .of_finite)

private theorem adjusted_eq_population (r w : Fin 2 → ℝ) :
    adjusted r w = Population.adjusted population.toMeasure assigned stratum observed r w := by
  have hT : MeasurableSet treated := MeasurableSet.of_discrete
  have hX : Measurable stratum := Measurable.of_discrete
  unfold adjusted Population.adjusted
  rw [FinDist.expect_eq_integral, ← FinDist.toMeasure_real_apply _ hT,
    augmentedMean_map_restrict _ hT.compl hT hX.aemeasurable .of_finite
      Integrable.of_finite.integrableOn,
    ← integral_indicator hT, ← integral_sub .of_finite .of_finite]
  congr 1
  refine integral_congr_ae (.of_forall fun i ↦ ?_)
  cases hi : assigned i <;> simp [treated, hi, Set.indicator, smul_eq_mul]

/-- The error is the control-mass-weighted sum of products of the two nuisance errors,
divided by the treated share. -/
theorem adjusted_sub_att (r w : Fin 2 → ℝ) :
    adjusted r w - att assigned 1 =
      (∑ s, cellMass assigned false s * (odds s - w s) * (regression s - r s)) /
        population.probEvent {i | assigned i = true} := by
  have hT : MeasurableSet treated := MeasurableSet.of_discrete
  have hX : Measurable stratum := Measurable.of_discrete
  have he : Measurable propensity := Measurable.of_discrete
  have h := Population.adjusted_sub_att (D := assigned) (Y := response 1)
    (Yobs := observed) (m := regression) (r := r) (w := w) (ρ := odds)
    Measurable.of_discrete hX treated_mass_pos Filter.EventuallyEq.rfl
    .of_finite .of_finite (untreated_condExp _) (untreated_condExp _) .of_finite .of_finite
    Integrable.of_finite.aestronglyMeasurable .of_finite .of_finite
    (map_restrict_absolutelyContinuous_compl hX hT he propensity_condExp propensity_lt_one)
    (rnDeriv_map_restrict_compl hX hT he propensity_condExp propensity_lt_one)
  rw [adjusted_eq_population, show att assigned 1 = Population.att population.toMeasure assigned
    (response 1) from att_eq_setIntegral _ _, h]
  rw [integral_fintype .of_finite, FinDist.toMeasure_real_apply _ hT]
  simp only [smul_eq_mul, control_covariate_mass, mul_assoc]

/-- Either nuisance may be correct separately in each stratum. -/
theorem att_eq_adjusted (r w : Fin 2 → ℝ) (h : ∀ s, w s = odds s ∨ r s = regression s) :
    att assigned 1 = adjusted r w := by
  symm
  rw [← sub_eq_zero, adjusted_sub_att]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rcases h s with hs | hs <;> simp [hs]

/-! ### Normalizing the arms separately -/

/-- The unit law conditional on the observed assignment arm. -/
def arm (d : Bool) : FinDist (Fin 4) :=
  population.conditionalOn {i | assigned i = d} (by rw [arm_mass]; cases d <;> norm_num)

/-- The density ratio of the two separately normalized stratum laws. -/
def normalizedRatio (s : Fin 2) : ℝ :=
  (arm true).map stratum s / (arm false).map stratum s

/-- Normalizing each arm multiplies the treatment odds by the control-to-treated share
ratio, here three. -/
theorem normalizedRatio_eq (s : Fin 2) : normalizedRatio s = 3 * odds s := by
  rw [normalizedRatio, odds_eq]
  fin_cases s <;> norm_num [arm, FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_succ,
    FinDist.conditionalOn_apply, FinDist.condProb_eq_ite, cellMass, population, assigned,
    stratum, FinDist.probEvent_eq_sum_ite]

/-- The adjusted contrast expressed as a difference of within-arm expectations. -/
def normalizedAdjusted (r w : Fin 2 → ℝ) : ℝ :=
  (arm true).expect (fun i ↦ observed i - r (stratum i)) -
    (arm false).expect (fun i ↦ w (stratum i) * (observed i - r (stratum i)))

/-- Rescaling any candidate weight by three preserves the contrast after normalizing
the arm distributions. -/
theorem normalizedAdjusted_eq (r w : Fin 2 → ℝ) :
    normalizedAdjusted r (fun s ↦ 3 * w s) = adjusted r w := by
  simp only [normalizedAdjusted, arm, FinDist.expect_conditionalOn, Finset.sum_filter]
  norm_num [adjusted, population, assigned, FinDist.expect_eq_sum,
    FinDist.pmf_eq_coe, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]
  ring

/-- Both weighting formulas recover the ATT with a zero regression. Using the normalized
ratio on the original masses instead gives zero. -/
theorem weighting_conventions :
    adjusted 0 odds = 2 ∧ normalizedAdjusted 0 normalizedRatio = 2 ∧
      adjusted 0 normalizedRatio = 0 := by
  have h : adjusted 0 odds = 2 :=
    (att_eq_adjusted _ _ fun _ ↦ .inl rfl).symm.trans treatment_effects.1
  refine ⟨h, ?_, ?_⟩
  · rw [show normalizedRatio = fun s ↦ 3 * odds s from funext normalizedRatio_eq,
      normalizedAdjusted_eq, h]
  · norm_num [adjusted, normalizedRatio_eq, odds_eq, cellMass, observed, population,
      assigned, response, stratum, FinDist.expect_eq_sum, FinDist.pmf_eq_coe,
      FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

/-! ### Losing control support -/

/-- Treat everyone in stratum 0 and nobody in stratum 1. -/
def separated (i : Fin 4) : Bool := decide (stratum i = 0)

/-- The treated stratum now has no controls. -/
theorem missing_controls :
    cellMass separated true 0 = 1 / 2 ∧ cellMass separated false 0 = 0 := by
  norm_num [cellMass, population, separated, stratum, FinDist.probEvent_eq_sum_ite,
    Fin.sum_univ_succ]

/-- The joint law of covariates, assignment and observed outcomes under separation. -/
def observedLaw (a : ℝ) : Measure (Fin 2 × Bool × ℝ) :=
  population.toMeasure.map
    (fun i ↦ (stratum i, separated i, PotentialResponse.select (response a) separated i))

/-- No observed outcome depends on the untreated outcome in the treated stratum. -/
theorem observedLaw_eq (a b : ℝ) : observedLaw a = observedLaw b := by
  unfold observedLaw
  congr 1
  funext i
  by_cases hi : stratum i = 0 <;> simp [response, separated, hi]

/-- The ATT depends on exactly the untreated outcome absent from the data. -/
theorem att_separated (a : ℝ) : att separated a = 3 - a := by
  norm_num [att, response, population, separated, stratum, FinDist.expect_eq_sum,
    FinDist.pmf_eq_coe, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]
  ring

/-- Two identical observed laws give different effects on the treated. -/
theorem not_identified :
    observedLaw 1 = observedLaw 0 ∧ att separated 1 = 2 ∧ att separated 0 = 3 := by
  exact ⟨observedLaw_eq _ _, by norm_num [att_separated], by norm_num [att_separated]⟩

end MathEconLib.Examples.Econometrics.ObservationalATT
