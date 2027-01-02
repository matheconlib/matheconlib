/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.MomentDensity
public import Mathlib.Probability.Martingale.Basic

/-!
# The elementary trading span on arbitrary dates

The gain on an interval, conditional on an event observable at its start, is a
martingale test. Include cash and work in `L¹` of a **pricing** probability. The
assets may be unbounded and there is no integrability condition under the reference
probability. Integrability at each date is imposed by the martingale property.
-/

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P Q R S : Measure Ω}

/-- One asset, one interval and an event known at the earlier date. -/
@[expose] public def Filtration.eventIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) : Set (Ω → ℝ) :=
  {g | ∃ (j : J) (s t : ι), s ≤ t ∧ ∃ A : Set Ω, MeasurableSet[𝓕 s] A ∧
    g = A.indicator (fun ω ↦ X j t ω - X j s ω)}

/-- Cash and finite linear combinations of event-restricted gains that admit an
`L¹(Q)` representative. Under a common martingale law every such gain is integrable.
The assets and the trading dates may belong to infinite index sets. -/
@[expose] public noncomputable def Filtration.tradingSpan (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) (Q : Measure Ω) [IsProbabilityMeasure Q] :
    Submodule ℝ (Lp ℝ 1 Q) :=
  momentSpan Q (fun g : 𝓕.eventIncrements X ↦ g.val)

/-- An elementary trade gives an integrable gain of mean zero under a common
martingale probability. -/
public theorem integrable_integral_eq_zero_of_mem_eventIncrements [IsFiniteMeasure Q]
    (h : ∀ j, Martingale (X j) 𝓕 Q) {g : Ω → ℝ} (hg : g ∈ 𝓕.eventIncrements X) :
    Integrable g Q ∧ (∫ ω, g ω ∂Q) = 0 := by
  obtain ⟨j, s, t, hst, A, hA, rfl⟩ := hg
  have hi := (h j).integrable
  refine ⟨((hi t).sub (hi s)).indicator (𝓕.le s _ hA), ?_⟩
  rw [integral_indicator (𝓕.le s _ hA),
    integral_sub (hi t).integrableOn (hi s).integrableOn,
    (h j).setIntegral_eq hst hA, sub_self]

/-- The zero mean tests characterize the martingale property for adapted processes
integrable at each date. -/
public theorem martingale_of_integral_eventIncrements_eq_zero [IsFiniteMeasure Q]
    (ha : ∀ j, StronglyAdapted 𝓕 (X j)) (hi : ∀ j t, Integrable (X j t) Q)
    (hz : ∀ g ∈ 𝓕.eventIncrements X, (∫ ω, g ω ∂Q) = 0) :
    ∀ j, Martingale (X j) 𝓕 Q := by
  intro j
  refine ⟨ha j, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi j t)
    (fun _ _ _ ↦ (hi j s).integrableOn) ?_ (ha j s).aestronglyMeasurable).symm
  intro A hA _
  have h := hz _ ⟨j, s, t, hst, A, hA, rfl⟩
  rw [integral_indicator (𝓕.le s _ hA),
    integral_sub (hi j t).integrableOn (hi j s).integrableOn] at h
  exact (sub_eq_zero.mp h).symm

/-- Two common martingale laws admit a common martingale midpoint. Both original
laws have density bounded by two relative to that midpoint. -/
public theorem exists_martingale_midpoint [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hr : R ≪ P) (hr' : P ≪ R) (hs : S ≪ P)
    (hR : ∀ j, Martingale (X j) 𝓕 R) (hS : ∀ j, Martingale (X j) 𝓕 S) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ j, Martingale (X j) 𝓕 Q) ∧ R + S = (2 : ℝ≥0∞) • Q := by
  let Q := (2 : ℝ≥0∞)⁻¹ • (R + S)
  have hQ : IsProbabilityMeasure Q := by
    constructor
    unfold Q
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  refine ⟨Q, hQ, (hr.add_left hs).smul_left _,
    (hr'.add_right S).smul_right (by norm_num), ?_, ?_⟩
  · refine martingale_of_integral_eventIncrements_eq_zero (fun j ↦ (hR j).1)
      (fun j t ↦ (((hR j).integrable t).add_measure
        ((hS j).integrable t)).smul_measure (by norm_num)) ?_
    intro g hg
    obtain ⟨hir, hzr⟩ := integrable_integral_eq_zero_of_mem_eventIncrements hR hg
    obtain ⟨his, hzs⟩ := integrable_integral_eq_zero_of_mem_eventIncrements hS hg
    unfold Q
    rw [integral_smul_measure, integral_add_measure hir his, hzr, hzs, add_zero, smul_zero]
  · unfold Q
    rw [smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

private lemma martingale_of_bounded_change [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hm : ∀ j, Martingale (X j) 𝓕 Q) (hr : R ≤ (2 : ℝ≥0∞) • Q)
    (he : ∀ g ∈ 𝓕.eventIncrements X, (∫ ω, g ω ∂R) = ∫ ω, g ω ∂Q) :
    ∀ j, Martingale (X j) 𝓕 R := by
  refine martingale_of_integral_eventIncrements_eq_zero (fun j ↦ (hm j).1)
    (fun j t ↦ (((hm j).integrable t).smul_measure (by norm_num)).mono_measure hr) ?_
  exact fun g hg ↦ (he g hg).trans (integrable_integral_eq_zero_of_mem_eventIncrements hm hg).2

/-- If a payoff in `L¹(Q)` is outside the closed trading span, two equivalent common
martingale laws give strictly higher and lower values than the original law.
They can be chosen with the original law as midpoint. -/
public theorem exists_martingales_of_notMem_closure_tradingSpan [IsProbabilityMeasure Q]
    (hm : ∀ j, Martingale (X j) 𝓕 Q)
    {g : Lp ℝ 1 Q} (hd : g ∉ closure (𝓕.tradingSpan X Q : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsProbabilityMeasure R ∧ R ≪ Q ∧ Q ≪ R ∧
      IsProbabilityMeasure S ∧ S ≪ Q ∧ Q ≪ S ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      (∀ j, Martingale (X j) 𝓕 R) ∧ (∀ j, Martingale (X j) 𝓕 S) ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) := by
  have hi (f : 𝓕.eventIncrements X) : Integrable f.val Q :=
    (integrable_integral_eq_zero_of_mem_eventIncrements hm f.property).1
  obtain ⟨R, S, hR, hr, hr', hS, hs, hs', he, hlo, hhi, hy⟩ :=
    exists_tilt_of_notMem_closure_momentSpan (Y := fun f : 𝓕.eventIncrements X ↦ f.val) hi hd
  refine ⟨R, S, hR, hr, hr', hS, hs, hs', he, ?_, ?_, hlo, hhi⟩
  · exact martingale_of_bounded_change hm (he ▸ Measure.le_add_right le_rfl)
      fun f hf ↦ (hy ⟨f, hf⟩).1.2
  · exact martingale_of_bounded_change hm (he ▸ Measure.le_add_left le_rfl)
      fun f hf ↦ (hy ⟨f, hf⟩).2.2

end MeasureTheory
