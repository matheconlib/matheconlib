/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Probability.Martingale.Basic

/-!
# Martingale event increments

An elementary gain is a price increment restricted to an event observable at the start
of the trade. The raw payoff and its bounded representative use the same event gain.
Under a finite measure the zero-mean tests characterize the martingale property for
adapted, integrable prices.
-/

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {𝓕 : Filtration ι m} {X : J → ι → Ω → ℝ} {P Q : Measure Ω}

-- Expand the common test in both definitions so callers can still unpack the witnesses.
local notation "EventGain(" 𝓕 ", " X ", " accepts ")" =>
  ∃ j s t, s ≤ t ∧ ∃ A, MeasurableSet[𝓕 s] A ∧
    accepts (Set.indicator A (fun ω ↦ X j t ω - X j s ω))

/-- One asset, one interval and an event known at the earlier date. -/
@[expose] public def Filtration.eventIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) : Set (Ω → ℝ) :=
  {g | EventGain(𝓕, X, fun y ↦ g = y)}

/-- The bounded representatives of event increments, modulo `P`-almost sure equality. -/
@[expose] public def Filtration.elementaryIncrements (𝓕 : Filtration ι m)
    (X : J → ι → Ω → ℝ) (P : Measure Ω) : Set (Lp ℝ ∞ P) :=
  {g | EventGain(𝓕, X, fun y ↦ g =ᵐ[P] y)}

/-- The bounded representatives in the separation test are precisely the event
increments admitting an `L∞` representative. -/
public theorem Filtration.mem_elementaryIncrements_iff {g : Lp ℝ ∞ P} :
    g ∈ 𝓕.elementaryIncrements X P ↔ ∃ f ∈ 𝓕.eventIncrements X, g =ᵐ[P] f := by
  constructor
  · rintro ⟨j, s, t, hst, A, hA, he⟩
    exact ⟨_, ⟨j, s, t, hst, A, hA, rfl⟩, he⟩
  · rintro ⟨_, ⟨j, s, t, hst, A, hA, rfl⟩, he⟩
    exact ⟨j, s, t, hst, A, hA, he⟩

/-- An elementary trade gives an integrable gain of mean zero under a common
martingale law of finite mass. -/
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

end MeasureTheory
