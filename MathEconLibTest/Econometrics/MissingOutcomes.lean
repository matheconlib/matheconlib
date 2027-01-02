/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.MissingOutcomes

/-!
# Missing outcomes: API pins

This client imports the public example. The respondent restriction carries its original mass.
-/

-- This module contains only `example`s.
set_option linter.privateModule false

open MeasureTheory MathEconLib.Examples.Econometrics.MissingOutcomes

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω}
  {S : Set Ω} {X : Ω → 𝒳} {Y Yobs : Ω → ℝ} {m r w e : 𝒳 → ℝ}

local notation "κ" => μ.restrict S
local notation "P" => Measure.map X μ
local notation "Q" => Measure.map X κ
local notation "ℱ" => MeasurableSpace.comap X inferInstance

example {Yobs' : Ω → ℝ} (h : Yobs =ᵐ[κ] Yobs') :
    adjusted μ S X Yobs r w = adjusted μ S X Yobs' r w :=
  adjusted_congr_ae h

example [IsFiniteMeasure μ] (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) :
    (fun x ↦ (Measure.rnDeriv P Q x).toReal) =ᵐ[Q] fun x ↦ 1 / e x :=
  respondent_densityRatio hX hS he response positive

example [IsProbabilityMeasure μ] (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) (consistent : Yobs =ᵐ[κ] Y)
    (hY : Integrable Y μ) (meanPopulation : μ[Y | ℱ] =ᵐ[μ] fun ω ↦ m (X ω))
    (meanRespondents : κ[Y | ℱ] =ᵐ[κ] fun ω ↦ m (X ω)) (hm : Integrable m P)
    (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x * (m x - r x)) Q) :
    adjusted μ S X Yobs r w - ∫ ω, Y ω ∂μ =
      ∫ x, (w x - 1 / e x) * (m x - r x) ∂Q :=
  adjusted_sub_mean hX hS he response positive consistent hY meanPopulation meanRespondents
    hm hr hw hwY hwr

example [IsProbabilityMeasure μ] (hX : Measurable X) (hS : MeasurableSet S) (he : Measurable e)
    (response : μ[S.indicator 1 | ℱ] =ᵐ[μ] fun ω ↦ e (X ω))
    (positive : ∀ᵐ ω ∂μ, 0 < e (X ω)) (consistent : Yobs =ᵐ[κ] Y)
    (hY : Integrable Y μ) (meanPopulation : μ[Y | ℱ] =ᵐ[μ] fun ω ↦ m (X ω))
    (meanRespondents : κ[Y | ℱ] =ᵐ[κ] fun ω ↦ m (X ω)) (hm : Integrable m P)
    (hr : Integrable r P) (hw : AEStronglyMeasurable w Q)
    (hwY : Integrable (fun ω ↦ w (X ω) * (Yobs ω - m (X ω))) κ)
    (correct : ∀ᵐ x ∂Q, w x = 1 / e x ∨ r x = m x) :
    ∫ ω, Y ω ∂μ = adjusted μ S X Yobs r w :=
  mean_eq_adjusted hX hS he response positive consistent hY meanPopulation meanRespondents
    hm hr hw hwY correct
