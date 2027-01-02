/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-!
# Regression adjustment with a weighting correction: API pins

This client imports only the public `MathEconLib` umbrella.
-/

-- This module contains only `example`s.
set_option linter.privateModule false

open MeasureTheory MathEconLib.Adjustment
open scoped ENNReal

namespace MathEconLibTest.Econometrics.Adjustment.AugmentedMean

variable {Ω 𝒳 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {κ : Measure Ω} {P : Measure 𝒳} {X : Ω → 𝒳} {Y : Ω → E} {m r : 𝒳 → E}
  {w ρ : 𝒳 → ℝ}

-- The error without overlap, for outcomes in a normed space and weights of any sign.
example (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (hwr : Integrable (fun ω ↦ w (X ω) • (m (X ω) - r (X ω))) κ) :
    augmentedMean P κ X Y r w - ∫ x, m x ∂P =
      ∫ ω, w (X ω) • (m (X ω) - r (X ω)) ∂κ - ∫ x, (m x - r x) ∂P :=
  augmentedMean_sub residual hwY hm hr hwr

-- Over finitely many strata the same error is a sum.
example [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳] [IsFiniteMeasure P]
    [IsFiniteMeasure κ] (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ) :
    augmentedMean P κ X Y r w - ∑ x, P.real {x} • m x =
      ∑ x, ((κ.map X).real {x} * w x - P.real {x}) • (m x - r x) :=
  augmentedMean_sub_eq_sum hX residual hwY

-- Without overlap, each stratum may balance or have a correct regression.
example [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳] [IsFiniteMeasure P]
    [IsFiniteMeasure κ] (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (correct : ∀ x, (κ.map X).real {x} * w x = P.real {x} ∨ r x = m x) :
    augmentedMean P κ X Y r w = ∑ x, P.real {x} • m x :=
  augmentedMean_eq_sum hX residual hwY correct

-- Bounds on the regression errors are needed only in the strata that do not balance.
example [CompleteSpace E] [Fintype 𝒳] [MeasurableSingletonClass 𝒳] [IsFiniteMeasure P]
    [IsFiniteMeasure κ] {B : 𝒳 → ℝ} (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (bound : ∀ x, (κ.map X).real {x} * w x ≠ P.real {x} → ‖m x - r x‖ ≤ B x) :
    ‖augmentedMean P κ X Y r w - ∑ x, P.real {x} • m x‖ ≤
      ∑ x, |(κ.map X).real {x} * w x - P.real {x}| * B x :=
  norm_augmentedMean_sub_sum_le hX residual hwY bound

-- The product form, and double robustness with a different correct function at each value.
example [SigmaFinite P] [SigmaFinite (κ.map X)] (hX : AEMeasurable X κ) (overlap : P ≪ κ.map X)
    (density : (fun x ↦ (P.rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X)) :
    augmentedMean P κ X Y r w - ∫ x, m x ∂P = ∫ x, (w x - ρ x) • (m x - r x) ∂κ.map X :=
  augmentedMean_sub_of_absolutelyContinuous hX overlap density residual hwY hm hr hwr

example [SigmaFinite P] [SigmaFinite (κ.map X)] (hX : AEMeasurable X κ) (overlap : P ≪ κ.map X)
    (density : (fun x ↦ (P.rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hm : Integrable m P) (hr : Integrable r P)
    (correct : ∀ᵐ x ∂κ.map X, w x = ρ x ∨ r x = m x) :
    augmentedMean P κ X Y r w = ∫ x, m x ∂P :=
  augmentedMean_eq hX overlap density residual hwY hm hr correct

-- A regression that is correct on both the source and the target needs no overlap. Being correct on
-- the source alone is not enough.
example [SigmaFinite P] [SigmaFinite (κ.map X)] (hX : AEMeasurable X κ)
    (residual : ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0)
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ) (hm : Integrable m P) :
    augmentedMean P κ X Y m w = ∫ x, m x ∂P :=
  augmentedMean_eq_of_restrict hX .univ (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
    (by simp) (.of_forall fun _ h ↦ (h trivial).elim) residual hwY hm hm

-- The residual condition from a conditional expectation.
example [CompleteSpace E] [IsFiniteMeasure κ] (hX : Measurable X) (hY : Integrable Y κ)
    (hm : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ) :
    ∫ ω, w (X ω) • (Y ω - m (X ω)) ∂κ = 0 :=
  integral_smul_sub_eq_zero hX hY hm hw hwY

-- The identity with defects holds for any reference functions, here for scalar outcomes.
example {Y r m w w₀ : Ω → ℝ} (t t₀ : ℝ) (hwY : Integrable (fun ω ↦ w ω * (Y ω - m ω)) κ)
    (hw₀Y : Integrable (fun ω ↦ w₀ ω * (Y ω - m ω)) κ)
    (hwr : Integrable (fun ω ↦ w ω * (r ω - m ω)) κ)
    (hw₀r : Integrable (fun ω ↦ w₀ ω * (r ω - m ω)) κ) :
    (t + ∫ ω, w ω * (Y ω - r ω) ∂κ) - (t₀ + ∫ ω, w₀ ω * (Y ω - m ω) ∂κ) =
      ∫ ω, (w ω - w₀ ω) * (m ω - r ω) ∂κ + (t - t₀ - ∫ ω, w₀ ω * (r ω - m ω) ∂κ) +
        ∫ ω, (w ω - w₀ ω) * (Y ω - m ω) ∂κ :=
  add_integral_bilin_sub (ContinuousLinearMap.mul ℝ ℝ) t t₀ hwY hw₀Y hwr hw₀r

-- Without defects only the product of the two errors remains.
example {Y r m w w₀ : Ω → ℝ} {t t₀ : ℝ} (residual : ∫ ω, (w ω - w₀ ω) * (Y ω - m ω) ∂κ = 0)
    (representer : t - t₀ = ∫ ω, w₀ ω * (r ω - m ω) ∂κ)
    (hwY : Integrable (fun ω ↦ w ω * (Y ω - m ω)) κ)
    (hw₀Y : Integrable (fun ω ↦ w₀ ω * (Y ω - m ω)) κ)
    (hwr : Integrable (fun ω ↦ w ω * (r ω - m ω)) κ)
    (hw₀r : Integrable (fun ω ↦ w₀ ω * (r ω - m ω)) κ) :
    (t + ∫ ω, w ω * (Y ω - r ω) ∂κ) - (t₀ + ∫ ω, w₀ ω * (Y ω - m ω) ∂κ) =
      ∫ ω, (w ω - w₀ ω) * (m ω - r ω) ∂κ :=
  add_integral_bilin_sub_of_orthogonal (ContinuousLinearMap.mul ℝ ℝ) residual representer hwY hw₀Y
    hwr hw₀r

-- The integral of a wanted outcome `Z` in a target with its own sample space: the error without
-- overlap, the product form, and double robustness.
section Target

variable [CompleteSpace E] {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsFiniteMeasure ν]
  [IsFiniteMeasure κ] {X' : Ω' → 𝒳} {Z : Ω' → E}

example (hX' : Measurable X') (hX : Measurable X) (hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hwr : Integrable (fun ω ↦ w (X ω) • (m (X ω) - r (X ω))) κ) :
    augmentedMean (ν.map X') κ X Y r w - ∫ ω, Z ω ∂ν =
      ∫ ω, w (X ω) • (m (X ω) - r (X ω)) ∂κ - ∫ x, (m x - r x) ∂ν.map X' :=
  augmentedMean_sub_integral hX' hX hZ hY target source hm hr hw hwY hwr

example (hX' : Measurable X') (hX : Measurable X) (hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (overlap : ν.map X' ≪ κ.map X)
    (density : (fun x ↦ ((ν.map X').rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (hwr : Integrable (fun x ↦ w x • (m x - r x)) (κ.map X)) :
    augmentedMean (ν.map X') κ X Y r w - ∫ ω, Z ω ∂ν =
      ∫ x, (w x - ρ x) • (m x - r x) ∂κ.map X :=
  augmentedMean_sub_integral_of_absolutelyContinuous hX' hX hZ hY target source overlap density hm
    hr hw hwY hwr

example (hX' : Measurable X') (hX : Measurable X) (hZ : Integrable Z ν) (hY : Integrable Y κ)
    (target : ν[Z | MeasurableSpace.comap X' inferInstance] =ᵐ[ν] fun ω ↦ m (X' ω))
    (source : κ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[κ] fun ω ↦ m (X ω))
    (overlap : ν.map X' ≪ κ.map X)
    (density : (fun x ↦ ((ν.map X').rnDeriv (κ.map X) x).toReal) =ᵐ[κ.map X] ρ)
    (hm : AEStronglyMeasurable m (ν.map X')) (hr : Integrable r (ν.map X'))
    (hw : AEStronglyMeasurable w (κ.map X))
    (hwY : Integrable (fun ω ↦ w (X ω) • (Y ω - m (X ω))) κ)
    (correct : ∀ᵐ x ∂κ.map X, w x = ρ x ∨ r x = m x) :
    augmentedMean (ν.map X') κ X Y r w = ∫ ω, Z ω ∂ν :=
  augmentedMean_eq_integral hX' hX hZ hY target source overlap density hm hr hw hwY correct

end Target

end MathEconLibTest.Econometrics.Adjustment.AugmentedMean
