/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.L1Dual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Perturbing a law that satisfies linear moment restrictions

Adjoin cash to the test functions and take their span in real `L¹`. If it is not
dense, separation produces two distinct **equivalent** probabilities whose midpoint
is the original law. Both give the original means to all the test functions.
-/

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω J : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {Y : J → Ω → ℝ}

/-- The linear span of the constant one and the integrable tests in `Y`, modulo
almost sure equality under `Q`. -/
@[expose] public noncomputable def momentSpan (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Y : J → Ω → ℝ) : Submodule ℝ (Lp ℝ 1 Q) :=
  Submodule.span ℝ (insert (Lp.const 1 Q (1 : ℝ)) {f | ∃ j, f =ᵐ[Q] Y j})

omit [IsProbabilityMeasure Q] in
private lemma separate_span (K : Submodule ℝ (Lp ℝ 1 Q))
    {g : Lp ℝ 1 Q} (hg : g ∉ closure (K : Set (Lp ℝ 1 Q))) :
    ∃ F : Lp ℝ 1 Q →L[ℝ] ℝ, (∀ f ∈ K, F f = 0) ∧ 0 < F g := by
  obtain ⟨F, a, hF, ha⟩ := geometric_hahn_banach_closed_point K.convex.closure
    isClosed_closure hg
  have ha' : 0 < a := by simpa using hF 0 (subset_closure K.zero_mem)
  refine ⟨F, fun f hf ↦ ?_, ha'.trans ha⟩
  by_contra h
  have he := hF _ (subset_closure (K.smul_mem (a / F f) hf))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at he
  exact lt_irrefl _ he

private noncomputable def tilt (Q : Measure Ω) (z : Ω → ℝ) (c : ℝ) : Measure Ω :=
  Q.withDensity fun ω ↦ ENNReal.ofReal (1 + c * z ω)

private lemma tilt_prop {z : Ω → ℝ} (hm : Measurable z) {C c : ℝ}
    (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) (hz : (∫ ω, z ω ∂Q) = 0) :
    IsProbabilityMeasure (tilt Q z c) ∧ tilt Q z c ≪ Q ∧ Q ≪ tilt Q z c ∧
    ∀ f : Ω → ℝ, Integrable f Q → Integrable f (tilt Q z c) ∧
      (∫ ω, f ω ∂tilt Q z c) = (∫ ω, f ω ∂Q) + c * ∫ ω, z ω * f ω ∂Q := by
  let w (ω : Ω) := 1 + c * z ω
  have hw : Measurable w := measurable_const.add (measurable_const.mul hm)
  have hsmall : ∀ᵐ ω ∂Q, |c * z ω| < 1 := by
    filter_upwards [hb] with ω hω
    rw [abs_mul, ← Real.norm_eq_abs (z ω)]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans_lt hc
  have hp : ∀ᵐ ω ∂Q, 0 < w ω := by
    filter_upwards [hsmall] with ω h
    unfold w
    linarith [(abs_lt.mp h).1]
  have he : (fun ω ↦ (ENNReal.ofReal (w ω)).toReal) =ᵐ[Q] w :=
    hp.mono fun _ h ↦ ENNReal.toReal_ofReal h.le
  have hi : Integrable z Q := Integrable.of_bound hm.aestronglyMeasurable C hb
  refine ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable
      (hp.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h).ne'), fun f hf ↦ ?_⟩
  · have hw' := (integrable_const (μ := Q) (1 : ℝ)).add (hi.const_mul c)
    unfold tilt
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := w) hw' (hp.mono fun _ h ↦ h.le)]
    simp [w, integral_add (integrable_const (1 : ℝ)) (hi.const_mul c), integral_const_mul, hz]
  · have hzi : Integrable (fun ω ↦ z ω * f ω) Q :=
      hf.bdd_smul C hm.aestronglyMeasurable hb
    have h : (fun ω ↦ (ENNReal.ofReal (w ω)).toReal • f ω) =ᵐ[Q]
        fun ω ↦ f ω + c * (z ω * f ω) := by
      filter_upwards [he] with ω hω
      dsimp at hω ⊢
      rw [hω, show w ω = 1 + c * z ω from rfl]
      ring
    unfold tilt
    rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ⟨(hf.add (hzi.const_mul c)).congr h.symm, ?_⟩
    rw [integral_congr_ae h, integral_add hf (hzi.const_mul c), integral_const_mul]

omit [IsProbabilityMeasure Q] in
private lemma tilt_add {z : Ω → ℝ} (hm : Measurable z) {C c : ℝ}
    (hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hc : |c| * C < 1) :
    tilt Q z c + tilt Q z (-c) = (2 : ℝ≥0∞) • Q := by
  have hw : Measurable (fun ω ↦ ENNReal.ofReal (1 + c * z ω)) :=
    (measurable_const.add (measurable_const.mul hm)).ennreal_ofReal
  unfold tilt
  rw [← withDensity_add_left hw, ← withDensity_const]
  refine withDensity_congr_ae ?_
  filter_upwards [hb] with ω hω
  have he : |c * z ω| < 1 := by
    rw [abs_mul, ← Real.norm_eq_abs (z ω)]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans_lt hc
  obtain ⟨h₁, h₂⟩ := abs_lt.mp he
  simp only [Pi.add_apply, neg_mul]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    show 1 + c * z ω + (1 + -(c * z ω)) = 2 by ring]
  norm_num

/-- A payoff outside the closed span has a strictly higher and a strictly lower
mean under equivalent probabilities with unchanged test means. Their midpoint is
the original probability. -/
public theorem exists_tilt_of_notMem_closure_momentSpan (hi : ∀ j, Integrable (Y j) Q)
    {g : Lp ℝ 1 Q} (hd : g ∉ closure (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsProbabilityMeasure R ∧ R ≪ Q ∧ Q ≪ R ∧
      IsProbabilityMeasure S ∧ S ≪ Q ∧ Q ≪ S ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      (∫ ω, g ω ∂S) < (∫ ω, g ω ∂Q) ∧ (∫ ω, g ω ∂Q) < (∫ ω, g ω ∂R) ∧
      ∀ j, (Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) ∧
        (Integrable (Y j) S ∧ (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) := by
  obtain ⟨F, hF, hg⟩ := separate_span _ hd
  obtain ⟨z, hb, he⟩ := Lp.exists_bounded_dual F
  rw [he] at hg
  have hz : (∫ ω, z ω ∂Q) = 0 := by
    have h := hF (Lp.const 1 Q (1 : ℝ)) (Submodule.subset_span (mem_insert _ _))
    rw [he] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [Lp.coeFn_const 1 Q (1 : ℝ)] with ω hω
    rw [hω, Function.const_apply, mul_one]
  have hY (j : J) : (∫ ω, z ω * Y j ω ∂Q) = 0 := by
    have hj := (hi j).coeFn_toL1
    have h := hF (hi j).toL1 (Submodule.subset_span (Or.inr ⟨j, hj⟩))
    rw [he] at h
    exact (integral_congr_ae (hj.mono fun _ hω ↦ by rw [hω])).symm.trans h
  let c := (‖F‖ + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsmall : |c| * ‖F‖ < 1 := by
    rw [abs_of_pos hc, inv_mul_lt_iff₀ (by positivity : 0 < ‖F‖ + 1), mul_one]
    exact lt_add_one _
  have hm := (Lp.stronglyMeasurable z).measurable
  obtain ⟨hr, hrq, hqr, hr'⟩ := tilt_prop hm hb hsmall hz
  obtain ⟨hs, hsq, hqs, hs'⟩ := tilt_prop hm hb (c := -c) (by rwa [abs_neg]) hz
  refine ⟨_, _, hr, hrq, hqr, hs, hsq, hqs, tilt_add hm hb hsmall, ?_, ?_, fun j ↦ ?_⟩
  · rw [(hs' _ (L1.integrable_coeFn g)).2]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hg)
  · rw [(hr' _ (L1.integrable_coeFn g)).2]
    exact lt_add_of_pos_right _ (mul_pos hc hg)
  · have h₁ := hr' _ (hi j)
    have h₂ := hs' _ (hi j)
    rw [hY j, mul_zero, add_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- If cash and the tests fail to span a dense subspace of `L¹(Q)`, the law `Q`
is the midpoint of two probabilities preserving all test means. Each law has the
same null sets as `Q`. The first is different from `Q`. -/
public theorem exists_tilt_of_not_dense_momentSpan (hi : ∀ j, Integrable (Y j) Q)
    (hd : ¬Dense (momentSpan Q Y : Set (Lp ℝ 1 Q))) :
    ∃ R S : Measure Ω, IsProbabilityMeasure R ∧ R ≪ Q ∧ Q ≪ R ∧
      IsProbabilityMeasure S ∧ S ≪ Q ∧ Q ≪ S ∧ R ≠ Q ∧ R + S = (2 : ℝ≥0∞) • Q ∧
      ∀ j, (Integrable (Y j) R ∧ (∫ ω, Y j ω ∂R) = ∫ ω, Y j ω ∂Q) ∧
        (Integrable (Y j) S ∧ (∫ ω, Y j ω ∂S) = ∫ ω, Y j ω ∂Q) := by
  obtain ⟨g, hg⟩ := not_forall.mp hd
  obtain ⟨R, S, hr, hrq, hqr, hs, hsq, hqs, he, _, hgt, hy⟩ :=
    exists_tilt_of_notMem_closure_momentSpan hi hg
  exact ⟨R, S, hr, hrq, hqr, hs, hsq, hqs, fun h ↦ hgt.ne (by rw [h]), he, hy⟩

end MeasureTheory
