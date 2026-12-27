/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Perturbing a martingale law

A bounded random variable with mean zero and zero moments against all elementary trades
can be used to tilt a martingale probability. The new law is equivalent and preserves the
martingale identities over the same time interval. Uniqueness thus forces the variable to
vanish almost surely.
-/

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℕ m}
    {P : Measure Ω} {S : ℕ → Ω → E}

/-- If a perturbation is observable at the start of a period it already has zero
moments against that period's martingale increments. -/
public theorem Martingale.setIntegral_smul_sub_eq_zero [IsFiniteMeasure P]
    (hM : Martingale S 𝓕 P)
    {t : ℕ} {z : Ω → ℝ} (hz : StronglyMeasurable[𝓕 t] z)
    (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (S (t + 1) - S t) P := (hM.integrable _).sub (hM.integrable _)
  have hz' := hi.bdd_smul C (hz.mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ hC)
  have he : P[S (t + 1) - S t | 𝓕 t] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (t + 1)) (hM.integrable t) (𝓕 t),
      hM.condExp_ae_eq t.le_succ] with ω hs hω
    rw [hs, Pi.sub_apply, hω,
      condExp_of_stronglyMeasurable (𝓕.le t) (hM.1 t) (hM.integrable t), sub_self, Pi.zero_apply]
  have he' : P[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[P] 0 := by
    refine (condExp_smul_of_aestronglyMeasurable_left hz.aestronglyMeasurable hz' hi).trans ?_
    filter_upwards [he] with ω hω
    simp [hω]
  change (∫ ω in A, (z • (S (t + 1) - S t)) ω ∂P) = 0
  rw [← setIntegral_condExp (𝓕.le t) hz' hA]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae he')

variable [IsProbabilityMeasure P]

/-- **The perturbation argument for uniqueness.** If the martingale law is unique at a
finite horizon, a bounded mean-zero random variable with zero cross-moments against all
event-restricted increments is almost surely zero. -/
public theorem Martingale.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero
    (hM : Martingale S 𝓕 P) {T : ℕ}
    (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q = P)
    {z : Ω → ℝ} (hm : StronglyMeasurable z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
    (hz : (∫ ω, z ω ∂P) = 0)
    (horth : ∀ t < T, ∀ A : Set Ω, MeasurableSet[𝓕 t] A →
      (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0) :
    z =ᵐ[P] 0 := by
  obtain ⟨C, hC⟩ := hb
  let c := (|C| + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let w (ω : Ω) := 1 + c * z ω
  have hw : Measurable w := measurable_const.add (measurable_const.mul hm.measurable)
  have hb' (ω : Ω) : |c * z ω| < 1 := by
    rw [abs_mul, abs_of_pos hc, ← Real.norm_eq_abs]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < |C| + 1)).mpr (by
      rw [mul_one]
      exact (hC ω).trans_lt ((le_abs_self C).trans_lt (lt_add_one _)))
  have hp (ω : Ω) : 0 < w ω := by
    unfold w
    linarith [(abs_lt.mp (hb' ω)).1]
  have hb₂ (ω : Ω) : ‖w ω‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (hp ω)]
    unfold w
    linarith [(abs_lt.mp (hb' ω)).2]
  let Q := P.withDensity fun ω ↦ ENNReal.ofReal (w ω)
  have hi : Integrable z P :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)
  have hw₁ : IsProbabilityMeasure Q := by
    constructor
    have hw' := (integrable_const (μ := P) (1 : ℝ)).add (hi.const_mul c)
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := w) hw' (ae_of_all _ fun ω ↦ (hp ω).le)]
    simp [w, integral_add (integrable_const (1 : ℝ)) (hi.const_mul c), integral_const_mul, hz]
  have hint (t : ℕ) : Integrable (S t) Q := by
    unfold Q
    rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _).le]
    exact (hM.integrable t).bdd_smul 2 hw.aestronglyMeasurable (ae_of_all _ hb₂)
  have hQ : Martingale (fun t ↦ S (min t T)) 𝓕 Q := by
    refine martingale_of_setIntegral_eq_succ
      (fun t ↦ (hM.1 _).mono (𝓕.mono (min_le_left t T))) (fun t ↦ hint _) ?_
    intro t A hA
    rcases lt_or_ge t T with ht | ht
    · rw [min_eq_left ht.le, min_eq_left (Nat.succ_le_of_lt ht)]
      suffices h : (∫ ω in A, S (t + 1) ω - S t ω ∂Q) = 0 by
        rw [integral_sub (hint (t + 1)).integrableOn (hint t).integrableOn] at h
        exact (sub_eq_zero.mp h).symm
      have hΔ : Integrable (S (t + 1) - S t) P := (hM.integrable _).sub (hM.integrable _)
      have hΔz := hΔ.bdd_smul C hm.aestronglyMeasurable (ae_of_all _ hC)
      unfold Q
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ (𝓕.le t A hA)]
      simp only [ENNReal.toReal_ofReal (hp _).le]
      simp only [w, add_smul, one_smul, mul_smul]
      have ha : Integrable (fun ω ↦ S (t + 1) ω - S t ω) P := hΔ
      have hb : Integrable (fun ω ↦ c • z ω • (S (t + 1) ω - S t ω)) P := hΔz.smul c
      rw [integral_add ha.integrableOn hb.integrableOn, integral_smul,
        horth t ht A hA, smul_zero, add_zero,
        integral_sub (hM.integrable (t + 1)).integrableOn (hM.integrable t).integrableOn,
        hM.setIntegral_eq t.le_succ hA, sub_self]
    · rw [min_eq_right ht, min_eq_right (ht.trans t.le_succ)]
  have he : Q = P := hu Q hw₁ (withDensity_absolutelyContinuous _ _)
    (withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun ω ↦ (ENNReal.ofReal_pos.mpr (hp ω)).ne')) hQ
  have hd : (fun ω ↦ ENNReal.ofReal (w ω)) =ᵐ[P] 1 :=
    (withDensity_eq_iff_of_sigmaFinite hw.ennreal_ofReal.aemeasurable
      aemeasurable_const).mp (he.trans withDensity_one.symm)
  filter_upwards [hd] with ω hω
  have h : w ω = 1 := by
    simpa [ENNReal.toReal_ofReal (hp ω).le] using congrArg ENNReal.toReal hω
  exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hc.ne'

end MeasureTheory
