/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Econometrics.Adjustment.AugmentedMean
public import MathEconLib.Econometrics.Adjustment.Propensity
public import MathEconLib.Econometrics.CausalInference.PotentialResponse
import Mathlib.Tactic.Abel

/-!
# Observational identification of the average treatment effect on the treated

The treated and control covariate laws retain their original population masses. A common
conditional mean for the untreated potential outcome links the counterfactual mean of the
treated to the observed controls. Under overlap, the adjustment error is a product of the
regression and weight errors, divided once by the treated mass. For a binary assignment,
treatment odds give the density ratio when the propensity is below one almost everywhere.

## References

* Peng Ding, [A First Course in Causal Inference](https://arxiv.org/abs/2305.18793v2),
  Assumption 13.1 and Theorems 13.1–13.2.
* [StatLean's observational ATT formulas](https://github.com/StatLean/Stat-Lean/blob/b972a0814e305fc132179660e3b2f9f1bfaf5b92/StatLean/CausalInference/Observational/ATT.lean).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open MathEconLib.Adjustment MathEconLib.CausalInference

namespace MathEconLib.Examples.Econometrics.ObservationalATT.Population

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- The mean difference between the two potential outcomes among the treated.
The quotient is zero if the treated mass is zero. -/
def att (μ : Measure Ω) (D : Ω → Bool) (Y : PotentialResponse Bool Ω ℝ) : ℝ :=
  (∫ ω in {ω | D ω = true}, Y true ω - Y false ω ∂μ) / μ.real {ω | D ω = true}

/-- The treated outcome total minus the regression-adjusted control total, divided by the treated
mass. The candidate weight is scaled for the original group masses and may be signed. -/
def adjusted (μ : Measure Ω) (D : Ω → Bool) (X : Ω → 𝒳) (Yobs : Ω → ℝ)
    (r w : 𝒳 → ℝ) : ℝ :=
  ((∫ ω in {ω | D ω = true}, Yobs ω ∂μ) -
    augmentedMean ((μ.restrict {ω | D ω = true}).map X)
      (μ.restrict {ω | D ω = true}ᶜ) X Yobs r w) / μ.real {ω | D ω = true}

variable {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → Bool} {X : Ω → 𝒳}
  {Y : PotentialResponse Bool Ω ℝ} {Yobs : Ω → ℝ} {m r w ρ e : 𝒳 → ℝ}

local notation "T" => Set.ofPred (fun ω ↦ D ω = true)
local notation "ν" => μ.restrict T
local notation "κ" => μ.restrict Tᶜ
local notation "P" => Measure.map X ν
local notation "Q" => Measure.map X κ

/-- Standardize the untreated regression to the covariate distribution of the treated.
The regression represents the conditional mean of the untreated potential outcome in the treated
group. Overlap is needed to determine this version from observed controls. -/
theorem att_eq_sub_integral (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (hm : Integrable m P) :
    att μ D Y = ((∫ ω in T, Yobs ω ∂μ) - ∫ x, m x ∂P) / μ.real T := by
  have hT : MeasurableSet T := hD (measurableSet_singleton true)
  have hobs : Yobs =ᵐ[ν] Y true := by
    filter_upwards [ae_restrict_of_ae consistent, ae_restrict_mem hT] with ω hω hωT
    have hd : D ω = true := hωT
    simpa [hd] using hω
  have hmean := integral_map_eq_integral_of_condExp hX meanT hm.aestronglyMeasurable
  apply (eq_div_iff hπ.ne').2
  rw [att, div_mul_cancel₀ _ hπ.ne', integral_sub hY1 hY0.restrict, integral_congr_ae hobs, hmean]

private theorem control_residual (hD : Measurable D) (hX : Measurable X)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ) :
    ∫ ω, w (X ω) * (Yobs ω - m (X ω)) ∂κ = 0 := by
  have hT : MeasurableSet T := hD (measurableSet_singleton true)
  have hobs : Yobs =ᵐ[κ] Y false := by
    filter_upwards [ae_restrict_of_ae consistent, ae_restrict_mem hT.compl] with ω hω hωC
    have hd : D ω = false := by simpa using hωC
    simpa [hd] using hω
  exact integral_smul_sub_eq_zero hX (hY0.restrict.congr hobs.symm)
    ((condExp_congr_ae hobs).trans meanC) hw hwY

/-- Under one-sided overlap, the error of the adjusted ATT is the control integral of
`(ρ - w) * (m - r)`, divided by the treated mass. Here `ρ` is the treated-to-control density ratio
and `m` is the common untreated conditional mean. -/
theorem adjusted_sub_att (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x * (m x - r x)) Q) (overlap : P ≪ Q)
    (density : (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] ρ) :
    adjusted μ D X Yobs r w - att μ D Y =
      (∫ x, (ρ x - w x) * (m x - r x) ∂Q) / μ.real T := by
  have herror := augmentedMean_sub_of_absolutelyContinuous hX.aemeasurable overlap density
    (control_residual hD hX consistent hY0 meanC hw hwY) hwY hm hr hwr
  rw [adjusted, att_eq_sub_integral hD hX hπ consistent hY0 hY1 meanT hm, ← sub_div]
  congr 1
  calc
    _ = -(augmentedMean P κ X Yobs r w - ∫ x, m x ∂P) := by abel
    _ = _ := by
      rw [herror, ← integral_neg]
      exact integral_congr_ae (.of_forall fun x ↦ by
        change -((w x - ρ x) * (m x - r x)) = (ρ x - w x) * (m x - r x)
        rw [← neg_mul, neg_sub])

/-- The adjusted contrast equals the ATT if at almost every control covariate value the weight or
the regression is correct. The correct nuisance may vary with the covariate value. -/
theorem att_eq_adjusted (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (overlap : P ≪ Q) (density : (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] ρ)
    (correct : ∀ᵐ x ∂Q, w x = ρ x ∨ r x = m x) :
    att μ D Y = adjusted μ D X Yobs r w := by
  have hcorrect := augmentedMean_eq hX.aemeasurable overlap density
    (control_residual hD hX consistent hY0 meanC hw hwY) hwY hm hr correct
  rw [att_eq_sub_integral hD hX hπ consistent hY0 hY1 meanT hm, adjusted, hcorrect]

/-- The ATT is the treated outcome total minus the odds-weighted control outcome total, divided
by the treated mass. A propensity of zero is allowed. -/
theorem att_eq_sub_integral_odds (hD : Measurable D) (hX : Measurable X) (hπ : 0 < μ.real T)
    (consistent : Yobs =ᵐ[μ] Y.select D) (hY0 : Integrable (Y false) μ)
    (hY1 : Integrable (Y true) ν)
    (meanT : ν[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[ν] fun ω ↦ m (X ω))
    (meanC : κ[Y false | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : Integrable m P) (he : Measurable e)
    (propensity : μ[Set.indicator T 1 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ e (X ω))
    (overlap : ∀ᵐ ω ∂μ, e (X ω) < 1)
    (hwY : Integrable (fun ω ↦ (e (X ω) / (1 - e (X ω))) * (Yobs ω - m (X ω))) κ) :
    att μ D Y = ((∫ ω in T, Yobs ω ∂μ) -
      ∫ ω in Tᶜ, (e (X ω) / (1 - e (X ω))) * Yobs ω ∂μ) / μ.real T := by
  have hT : MeasurableSet T := hD (measurableSet_singleton true)
  have hw : AEStronglyMeasurable (fun x ↦ e x / (1 - e x)) Q :=
    (he.div (measurable_const.sub he)).aestronglyMeasurable
  have h := att_eq_adjusted (r := 0) (w := fun x ↦ e x / (1 - e x))
    hD hX hπ consistent hY0 hY1 meanT meanC hm (integrable_zero _ _ _) hw hwY
    (map_restrict_absolutelyContinuous_compl hX hT he propensity overlap)
    (rnDeriv_map_restrict_compl hX hT he propensity overlap) (.of_forall fun _ ↦ .inl rfl)
  simpa [adjusted, augmentedMean, smul_eq_mul] using h

end MathEconLib.Examples.Econometrics.ObservationalATT.Population
