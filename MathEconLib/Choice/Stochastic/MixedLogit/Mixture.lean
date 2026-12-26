/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Probability mixtures of share systems

Coordinatewise integration preserves the simplex, continuity, absent-option shares,
and strict group substitution. The mixing law may have atoms or unbounded support.
Bounded shares provide domination and integrability, so the results require no
moment conditions on the underlying type parameters. Measurability of each share
coordinate is an explicit premise, and component properties need hold only almost
everywhere under the mixing law.
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open MeasureTheory Set
open scoped BigOperators

variable {J : Type*} [Fintype J]
variable {T : Type*} [MeasurableSpace T]

/-- Strict pointwise inequalities survive integration against any probability law. -/
theorem integral_lt_of_pointwise (μ : Measure T) [IsProbabilityMeasure μ] {f g : T → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hlt : ∀ t, f t < g t) :
    (∫ t, f t ∂μ) < ∫ t, g t ∂μ := by
  have hle : f ≤ᵐ[μ] g := Filter.Eventually.of_forall fun t ↦ (hlt t).le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he ↦ ?_
  obtain ⟨t, ht⟩ := ((integral_eq_iff_of_ae_le hf hg hle).mp he).exists
  exact (hlt t).ne ht

/-- Coordinatewise population shares. Integrability is established below on the simplex. -/
noncomputable def mixture (μ : Measure T) (f : T → (J → ℝ) → J → ℝ)
    (x : J → ℝ) (j : J) : ℝ := ∫ t, f t x j ∂μ

private lemma share_norm_le_one {F : (J → ℝ) → J → ℝ}
    (hF : ShareSystem F) {x : J → ℝ} (hx : x ∈ simplex J) (j : J) :
    ‖F x j‖ ≤ 1 := by
  have hm := hF.maps hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hm.1 j), ← hm.2]
  exact Finset.single_le_sum (fun k _ => hm.1 k) (Finset.mem_univ j)

/-- Shares are integrable under any finite measure: their simplex coordinates are bounded by one. -/
theorem mixture_integrable (μ : Measure T) [IsFiniteMeasure μ]
    (f : T → (J → ℝ) → J → ℝ)
    (hshare : ∀ᵐ t ∂μ, ShareSystem (f t))
    (hmeas : ∀ x ∈ simplex J, ∀ j, AEStronglyMeasurable (fun t => f t x j) μ)
    {x : J → ℝ} (hx : x ∈ simplex J) (j : J) :
    Integrable (fun t => f t x j) μ := by
  apply (integrable_const (1 : ℝ)).mono' (hmeas x hx j)
  filter_upwards [hshare] with t ht using share_norm_le_one ht hx j

/-- Arbitrary probability mixtures preserve continuous, face-preserving share systems.
Only scalar section measurability and almost-everywhere share-system assumptions are required. -/
theorem mixture_shareSystem (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T → (J → ℝ) → J → ℝ)
    (hshare : ∀ᵐ t ∂μ, ShareSystem (f t))
    (hmeas : ∀ x ∈ simplex J, ∀ j, AEStronglyMeasurable (fun t => f t x j) μ) :
    ShareSystem (mixture μ f) := by
  constructor
  · intro x hx
    constructor
    · intro j
      apply integral_nonneg_of_ae
      filter_upwards [hshare] with t ht using (ht.maps hx).1 j
    · rw [show (∑ j, mixture μ f x j) = ∫ t, ∑ j, f t x j ∂μ from
        (integral_finsetSum Finset.univ
          (fun j _ => mixture_integrable μ f hshare hmeas hx j)).symm]
      calc
        (∫ t, ∑ j, f t x j ∂μ) = ∫ _, (1 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hshare] with t ht using (ht.maps hx).2
        _ = 1 := by simp
  · apply continuousOn_pi.mpr
    intro j
    apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
    · exact fun x hx => hmeas x hx j
    · intro x hx
      filter_upwards [hshare] with t ht using share_norm_le_one ht hx j
    · exact integrable_const 1
    · filter_upwards [hshare] with t ht using continuousOn_pi.mp ht.continuous j
  · intro x hx j hj
    change (∫ t, f t x j ∂μ) = 0
    calc
      (∫ t, f t x j ∂μ) = ∫ _, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hshare] with t ht using ht.face x hx j hj
      _ = 0 := by simp

/-- Weak group substitution almost everywhere, together with a positive mass of strict
contributors for each comparison, implies strict group substitution of population shares.
The exceptional null set may depend on the comparison. -/
theorem mixture_gains_of_pos (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T → (J → ℝ) → J → ℝ)
    (hshare : ∀ᵐ t ∂μ, ShareSystem (f t))
    (hmeas : ∀ x ∈ simplex J, ∀ j, AEStronglyMeasurable (fun t => f t x j) μ)
    (hweak : ∀ x ∈ simplex J, ∀ y ∈ simplex J, ∀ S : Finset J, S.Nonempty →
      (∀ j ∈ S, y j < x j) → (∀ j ∉ S, x j ≤ y j) →
      ∀ᵐ t ∂μ, (∑ j ∈ S, f t y j) ≤ ∑ j ∈ S, f t x j)
    (hpos : ∀ x ∈ simplex J, ∀ y ∈ simplex J, ∀ S : Finset J, S.Nonempty →
      (∀ j ∈ S, y j < x j) → (∀ j ∉ S, x j ≤ y j) →
      0 < μ {t | (∑ j ∈ S, f t y j) < ∑ j ∈ S, f t x j}) :
    Gains (mixture μ f) := by
  intro x hx y hy S hS hlt hle
  have hxint := integrable_finsetSum S (fun j _ => mixture_integrable μ f hshare hmeas hx j)
  have hyint := integrable_finsetSum S (fun j _ => mixture_integrable μ f hshare hmeas hy j)
  have hweak' := hweak x hx y hy S hS hlt hle
  change (∑ j ∈ S, ∫ t, f t y j ∂μ) < ∑ j ∈ S, ∫ t, f t x j ∂μ
  rw [← integral_finsetSum S (fun j _ => mixture_integrable μ f hshare hmeas hy j),
    ← integral_finsetSum S (fun j _ => mixture_integrable μ f hshare hmeas hx j)]
  apply lt_of_le_of_ne (integral_mono_ae hyint hxint hweak')
  intro heq
  have heqae := (integral_eq_iff_of_ae_le hyint hxint hweak').mp heq
  have hnlt : ∀ᵐ t ∂μ, ¬ (∑ j ∈ S, f t y j) < ∑ j ∈ S, f t x j := by
    filter_upwards [heqae] with t ht
    exact not_lt_of_ge ht.ge
  have hzero : μ {t | (∑ j ∈ S, f t y j) < ∑ j ∈ S, f t x j} = 0 := by
    simpa only [not_not] using ae_iff.mp hnlt
  exact (hpos x hx y hy S hS hlt hle).ne' hzero

/-- Almost-everywhere strict group substitution survives probability mixing.
The bounded share coordinates supply all needed integrability; no coefficient moments enter. -/
theorem mixture_gains (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T → (J → ℝ) → J → ℝ)
    (hshare : ∀ᵐ t ∂μ, ShareSystem (f t))
    (hmeas : ∀ x ∈ simplex J, ∀ j, AEStronglyMeasurable (fun t => f t x j) μ)
    (hgains : ∀ᵐ t ∂μ, Gains (f t)) : Gains (mixture μ f) := by
  apply mixture_gains_of_pos μ f hshare hmeas
  · intro x hx y hy S hS hlt hle
    filter_upwards [hgains] with t ht using (ht x hx y hy S hS hlt hle).le
  · intro x hx y hy S hS hlt hle
    have heq : μ {t | (∑ j ∈ S, f t y j) < ∑ j ∈ S, f t x j} = μ Set.univ := by
      apply measure_congr
      filter_upwards [hgains] with t ht
      simp only [Set.mem_univ, iff_true]
      exact ht x hx y hy S hS hlt hle
    rw [heq, measure_univ]
    exact zero_lt_one

end MathEconLib.Choice.Stochastic.MixedLogit
