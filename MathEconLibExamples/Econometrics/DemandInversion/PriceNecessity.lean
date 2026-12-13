/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Necessary population inequalities for a common focal utility increase -/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

open MeasureTheory
open scoped BigOperators

private theorem positive_integral {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℝ)
    (hi : Integrable f μ) (hp : ∀ t, 0 < f t) : 0 < ∫ t, f t ∂μ := by
  have hn : 0 ≤ ∫ t, f t ∂μ := integral_nonneg (fun t => (hp t).le)
  apply lt_of_le_of_ne hn
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun t => (hp t).le) hi).mp h.symm
  obtain ⟨t, ht⟩ := he.exists
  exact (ne_of_gt (hp t)) ht

/-- A common focal-price cut restricts the conditional nonfocal shares under any
stable probability law. Equality forces all observed conditional means to agree. -/
theorem price_cut_necessary {K T : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    (p : T → K → ℝ) (z : T → ℝ) (s u : K → ℝ) (r : ℝ)
    (hr : 1 < r) (hp : ∀ t k, 0 < p t k)
    (hpmeas : ∀ k, AEMeasurable (fun t => p t k) μ)
    (hzmeas : AEMeasurable z μ) (hz : ∀ t, 0 < z t ∧ z t < 1)
    (hpsum : ∀ t, ∑ k, p t k < 1)
    (hbalance : ∀ t, (∑ k, p t k) * (1 + (r - 1) * z t) = r * z t)
    (hs : ∀ k, ∫ t, p t k ∂μ = s k)
    (hu : ∀ k, ∫ t, p t k * z t ∂μ = s k * u k) :
    (∀ k, 0 < u k ∧ u k < 1) ∧
      ((∑ k, s k / u k) < r - (r - 1) * (∑ k, s k) ∨
       ((∑ k, s k / u k) = r - (r - 1) * (∑ k, s k) ∧
        ∀ i j, u i = u j)) := by
  have psum_nonneg (t : T) : 0 ≤ ∑ k, p t k :=
    Finset.sum_nonneg (fun k _ => (hp t k).le)
  have ple (t : T) (k : K) : p t k ≤ ∑ l, p t l :=
    Finset.single_le_sum (fun l _ => (hp t l).le) (Finset.mem_univ k)
  have pint (k : K) : Integrable (fun t => p t k) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hpmeas k).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (hp t k)]
      exact (ple t k).trans (hpsum t).le)
  have pzint (k : K) : Integrable (fun t => p t k * z t) μ := by
    apply (pint k).mono' ((hpmeas k).mul hzmeas).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by
      change ‖p t k * z t‖ ≤ p t k
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (hp t k) (hz t).1)]
      exact mul_le_of_le_one_right (hp t k).le (hz t).2.le)
  have urange (k : K) : 0 < u k ∧ u k < 1 := by
    have hpos := positive_integral μ _ (pzint k) (fun t => mul_pos (hp t k) (hz t).1)
    rw [hu k] at hpos
    have hlt := positive_integral μ (fun t => p t k - p t k * z t)
      ((pint k).sub (pzint k)) (fun t => by
        have := mul_lt_of_lt_one_right (hp t k) (hz t).2
        linarith)
    rw [integral_sub (pint k) (pzint k), hs k, hu k] at hlt
    constructor <;> nlinarith
  have divsum (t : T) : (∑ k, p t k) / z t = r - (r - 1) * ∑ k, p t k := by
    apply (div_eq_iff (ne_of_gt (hz t).1)).2
    nlinarith [hbalance t]
  have qint (k : K) : Integrable (fun t => p t k / z t) μ := by
    apply (integrable_const r).mono' ((hpmeas k).div hzmeas).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by
      change ‖p t k / z t‖ ≤ r
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (hp t k) (hz t).1)]
      calc
        p t k / z t ≤ (∑ l, p t l) / z t := div_le_div_of_nonneg_right (ple t k) (hz t).1.le
        _ = r - (r - 1) * ∑ l, p t l := divsum t
        _ ≤ r := by nlinarith [psum_nonneg t])
  let gap (k : K) (t : T) := p t k / z t - 2 * p t k / u k + p t k * z t / (u k)^2
  have gint (k : K) : Integrable (gap k) μ :=
    ((qint k).sub (((pint k).const_mul 2).div_const (u k))).add
      ((pzint k).div_const ((u k)^2))
  have geq (k : K) (t : T) : gap k t = p t k * (z t - u k)^2 / (z t * (u k)^2) := by
    dsimp [gap]
    field_simp [ne_of_gt (hz t).1, ne_of_gt (urange k).1]
    ring
  have gnonneg (k : K) (t : T) : 0 ≤ gap k t := by
    rw [geq]
    exact div_nonneg (mul_nonneg (hp t k).le (sq_nonneg _))
      (mul_nonneg (hz t).1.le (sq_nonneg _))
  have gval (k : K) : ∫ t, gap k t ∂μ = (∫ t, p t k / z t ∂μ) - s k / u k := by
    dsimp [gap]
    rw [integral_add (show Integrable (fun t => p t k / z t - 2 * p t k / u k) μ from
      (qint k).sub (((pint k).const_mul 2).div_const (u k)))
      ((pzint k).div_const ((u k)^2)),
      integral_sub (qint k) (show Integrable (fun t => 2 * p t k / u k) μ from
        ((pint k).const_mul 2).div_const (u k)),
      integral_div, integral_const_mul, integral_div, hs k, hu k]
    field_simp [ne_of_gt (urange k).1]
    ring
  have total : (∑ k, ∫ t, p t k / z t ∂μ) = r - (r - 1) * ∑ k, s k := by
    rw [← integral_finsetSum _ (fun k _ => qint k)]
    have hf : (fun t => ∑ k, p t k / z t) = (fun t => r - (r-1) * ∑ k, p t k) := by
      funext t
      rw [← Finset.sum_div, divsum]
    rw [hf, integral_sub (integrable_const r)
      ((integrable_finsetSum _ (fun k _ => pint k)).const_mul (r-1)),
      integral_const, integral_const_mul, integral_finsetSum _ (fun k _ => pint k)]
    simp [hs]
  have bound (k : K) : s k / u k ≤ ∫ t, p t k / z t ∂μ := by
    have : 0 ≤ ∫ t, gap k t ∂μ := integral_nonneg (gnonneg k)
    rw [gval k] at this
    linarith
  have allbound : (∑ k, s k / u k) ≤ r - (r - 1) * ∑ k, s k := by
    rw [← total]
    exact Finset.sum_le_sum (fun k _ => bound k)
  refine ⟨urange, ?_⟩
  rcases lt_or_eq_of_le allbound with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have each (k : K) : ∫ t, gap k t ∂μ = 0 := by
      have sums : (∑ l, ∫ t, gap l t ∂μ) = 0 := by
        simp_rw [gval]
        rw [Finset.sum_sub_distrib, total, heq]
        ring
      have hh : (∫ t, gap k t ∂μ) ≤ ∑ l, ∫ t, gap l t ∂μ :=
        Finset.single_le_sum (f := fun l => ∫ t, gap l t ∂μ)
        (fun l (_ : l ∈ Finset.univ) => integral_nonneg (μ := μ) (gnonneg l)) (Finset.mem_univ k)
      rw [sums] at hh
      exact le_antisymm hh (integral_nonneg (gnonneg k))
    have zeq (k : K) : z =ᵐ[μ] fun _ => u k := by
      have he := (integral_eq_zero_iff_of_nonneg (gnonneg k) (gint k)).mp (each k)
      filter_upwards [he] with t ht
      change gap k t = 0 at ht
      rw [geq] at ht
      have hd : z t * (u k)^2 ≠ 0 := mul_ne_zero (ne_of_gt (hz t).1)
        (pow_ne_zero _ (ne_of_gt (urange k).1))
      have hn := (div_eq_zero_iff).mp ht
      have hsq : (z t - u k)^2 = 0 := by
        rcases hn with hn | hn
        · exact (mul_eq_zero.mp hn).resolve_left (ne_of_gt (hp t k))
        · exact (hd hn).elim
      nlinarith [sq_nonneg (z t - u k)]
    intro i j
    obtain ⟨t, hi, hj⟩ := ((zeq i).and (zeq j)).exists
    exact hi.symm.trans hj

/-- Every stable BLP population satisfies the observable one-cut test. -/
theorem priceCutTest_of_blpShare {K T : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    (v : T → K → ℝ) (hv : ∀ k, AEMeasurable (fun i ↦ v i k) μ)
    {r : ℝ} (hr : 1 < r) :
    PriceCutTest (blpShare μ v 0) (blpShare μ v (fun _ ↦ -Real.log r)) r := by
  let p := typeChoice v 0
  let q := typeChoice v (fun _ ↦ -Real.log r)
  let z := fun i => ∑ k, q i k
  have hp (i : T) (k : K) : 0 < p i k := typeChoice_pos v 0 i k
  have hq (i : T) (k : K) : 0 < q i k :=
    typeChoice_pos v (fun _ ↦ -Real.log r) i k
  have hz (i : T) : 0 < z i ∧ z i < 1 := by
    refine ⟨?_, typeChoice_sum_lt_one v (fun _ ↦ -Real.log r) i⟩
    exact Finset.sum_pos (fun k _ => hq i k) Finset.univ_nonempty
  have hbal (i : T) : (∑ k, p i k) * (1 + (r - 1) * z i) = r * z i := by
    calc
      _ = ∑ k, (p i k + (r-1) * (p i k * z i)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      _ = ∑ k, r * q i k := Finset.sum_congr rfl (fun k _ =>
        (priceCut_type_response v i hr k).symm)
      _ = r * z i := by rw [Finset.mul_sum]
  have hpi (k : K) : Integrable (fun i => p i k) μ := blpShare_integrable μ v hv 0 k
  have hqi (k : K) : Integrable (fun i => q i k) μ :=
    blpShare_integrable μ v hv (fun _ ↦ -Real.log r) k
  have hs (k : K) : 0 < blpShare μ v 0 k := positive_integral μ _ (hpi k) (fun i ↦ hp i k)
  apply price_cut_necessary μ p z (blpShare μ v 0)
    (priceCutMean (blpShare μ v 0) (blpShare μ v (fun _ ↦ -Real.log r)) r) r hr hp
    (fun k => typeChoice_aemeasurable μ v hv 0 k)
    (Finset.aemeasurable_fun_sum _ (fun k _ =>
      typeChoice_aemeasurable μ v hv (fun _ ↦ -Real.log r) k)) hz
    (typeChoice_sum_lt_one v 0) hbal (fun _ => rfl)
  intro k
  have hfun : (fun i => p i k * z i) = (fun i => (r * q i k - p i k) / (r - 1)) := by
    funext i
    apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hr))).2
    have h := priceCut_type_response v i hr k
    change r * q i k = p i k + (r-1) * (p i k * z i) at h
    nlinarith
  rw [hfun, integral_div, integral_sub ((hqi k).const_mul r) (hpi k), integral_const_mul]
  change (r * blpShare μ v (fun _ ↦ -Real.log r) k - blpShare μ v 0 k) / (r-1) =
    blpShare μ v 0 k * priceCutMean (blpShare μ v 0)
      (blpShare μ v (fun _ ↦ -Real.log r)) r k
  unfold priceCutMean
  field_simp [ne_of_gt (hs k), sub_ne_zero.mpr (ne_of_gt hr)]

end MathEconLib.Examples.Econometrics.DemandInversion
