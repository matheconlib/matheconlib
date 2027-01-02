/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.ObservationalATT
import Mathlib.Tactic.NormNum

/-!
# Finite observational ATT checks

The weight error is true odds minus candidate weight. The adjustment divides once by
the treated share. The two weighting conventions agree after changing the scale of the
weights. When controls disappear from the treated stratum, no function of the observed
law can recover the ATT for every value of the missing untreated outcome.
-/

set_option linter.privateModule false

open MathEconLib.Examples.Econometrics.ObservationalATT MathEconLib.Probability MeasureTheory

section Population

open MathEconLib.CausalInference

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Ω} {D : Ω → Bool} {X : Ω → 𝒳}
  {Y : PotentialResponse Bool Ω ℝ} {Yobs : Ω → ℝ} {m r w ρ e : 𝒳 → ℝ}

local notation "T" => Set.ofPred (fun ω ↦ D ω = true)
local notation "ν" => μ.restrict T
local notation "κ" => μ.restrict Tᶜ
local notation "P" => Measure.map X ν
local notation "Q" => Measure.map X κ

-- A common mean on the treated arm gives the standardization formula.
example [IsFiniteMeasure μ] (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (hm : Integrable m P) :
    Population.att μ D Y = ((∫ ω in T, Yobs ω ∂μ) - ∫ x, m x ∂P) / μ.real T := by
  exact Population.att_eq_sub_integral hD hX hπ consistent hY0 hY1 meanT hm

-- The adjustment subtracts the control remainder and divides by treated mass once.
example [IsFiniteMeasure μ] (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x * (m x - r x)) Q)
    (overlap : P ≪ Q) (density : (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] ρ) :
    Population.adjusted μ D X Yobs r w - Population.att μ D Y =
      (∫ x, (ρ x - w x) * (m x - r x) ∂Q) / μ.real T := by
  exact Population.adjusted_sub_att hD hX hπ consistent hY0 hY1 meanT meanC hm hr hw hwY hwr
    overlap density

example [IsFiniteMeasure μ] (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (overlap : P ≪ Q) (density : (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] ρ)
    (correct : ∀ᵐ x ∂Q, w x = ρ x ∨ r x = m x) :
    Population.att μ D Y = Population.adjusted μ D X Yobs r w := by
  exact Population.att_eq_adjusted hD hX hπ consistent hY0 hY1 meanT meanC hm hr hw hwY overlap
    density correct

-- The propensity only has an upper support restriction.
example [IsFiniteMeasure μ] (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (he : Measurable e)
    (propensity : μ[Set.indicator T 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ e (X ω))
    (support : ∀ᵐ ω ∂μ, e (X ω) < 1)
    (weighted : Integrable (fun ω ↦ e (X ω) / (1 - e (X ω)) * (Yobs ω - m (X ω))) κ) :
    Population.att μ D Y = ((∫ ω in T, Yobs ω ∂μ) -
      ∫ ω in Tᶜ, e (X ω) / (1 - e (X ω)) * Yobs ω ∂μ) / μ.real T := by
  exact Population.att_eq_sub_integral_odds hD hX hπ consistent hY0 hY1 meanT meanC hm he
    propensity support weighted

end Population

example : att assigned 1 = 2 ∧ population.expect (response 1 true - response 1 false) = 4 :=
  treatment_effects

example : (∀ s, 0 < cellMass assigned true s → 0 < cellMass assigned false s) ∧
    cellMass assigned true 1 = 0 ∧ 0 < cellMass assigned false 1 :=
  one_sided_overlap

example (r w : Fin 2 → ℝ) :
    adjusted r w - att assigned 1 =
      (∑ s, cellMass assigned false s * (odds s - w s) * (regression s - r s)) /
        population.probEvent {i | assigned i = true} :=
  adjusted_sub_att r w

-- With neither correction the observed treated mean exceeds the ATT by one.
example : adjusted 0 0 - att assigned 1 = 1 := by
  rw [adjusted_sub_att]
  norm_num [odds_eq, regression, cellMass, assigned, stratum, population,
    Fin.sum_univ_succ, FinDist.probEvent_eq_sum_ite]

-- Odds weighting with a zero regression, wrong in the treated stratum.
example : (0 : Fin 2 → ℝ) 0 ≠ regression 0 ∧ adjusted 0 odds = 2 :=
  ⟨by norm_num [regression], weighting_conventions.1⟩

-- Standardization uses the correct regression even though the zero weight is wrong.
example : (0 : Fin 2 → ℝ) 0 ≠ odds 0 ∧ adjusted regression 0 = 2 := by
  refine ⟨?_, (att_eq_adjusted _ _ fun _ ↦ .inr rfl).symm.trans treatment_effects.1⟩
  rw [odds, (stratum_profile 0).2]
  norm_num

-- Correctness can switch between strata.
example : adjusted (fun s ↦ if s = 0 then 0 else regression s)
    (fun s ↦ if s = 0 then odds s else -1) = 2 := by
  refine (att_eq_adjusted _ _ ?_).symm.trans treatment_effects.1
  intro s
  by_cases h : s = 0 <;> simp [h]

example : odds 0 = 1 ∧ normalizedRatio 0 = 3 := by
  rw [normalizedRatio_eq, odds, (stratum_profile 0).2]
  norm_num

example : normalizedAdjusted 0 normalizedRatio = 2 ∧ adjusted 0 normalizedRatio = 0 :=
  weighting_conventions.2

example : cellMass separated true 0 = 1 / 2 ∧ cellMass separated false 0 = 0 :=
  missing_controls

example : observedLaw 1 = observedLaw 0 ∧ att separated 1 = 2 ∧ att separated 0 = 3 :=
  not_identified

example : ¬ ∃ f : Measure (Fin 2 × Bool × ℝ) → ℝ, ∀ a, f (observedLaw a) = att separated a := by
  rintro ⟨f, hf⟩
  have h := congrArg f (observedLaw_eq 1 0)
  rw [hf, hf, not_identified.2.1, not_identified.2.2] at h
  norm_num at h
