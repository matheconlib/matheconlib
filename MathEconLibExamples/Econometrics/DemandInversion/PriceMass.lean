/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceCut
import MathEconLib.Probability.FinDist.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructing a common BLP population from rival choice masses

Index the latent types by `I`. For type `i`, `x i k` is the joint mass
choosing rival `k` before the cut and `z i` is its conditional probability
of buying any rival afterwards. The focal purchase mass follows from
logit odds. A single reciprocal moment makes the population sum to one.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

open MeasureTheory MathEconLib.Probability

universe u
variable {K I : Type u} [Fintype K] [Fintype I]

private theorem priceCut_row {a z r : ℝ} (ha : 0 < a)
    (hz : 0 < z ∧ z < 1) (hr : 1 < r) :
    let w := (a / z + (r - 1) * a) / r
    0 < w - a ∧ (r * (w - a) + a) * z = a ∧
      w * r = (r * (w - a) + a) * (1 + (r - 1) * z) := by
  have hr0 : 0 < r := by linarith
  have h := hz.1
  dsimp only
  have ht : a < a / z := (lt_div_iff₀ h).mpr (mul_lt_of_lt_one_right ha hz.2)
  refine ⟨sub_pos.mpr ((lt_div_iff₀ hr0).mpr (by linarith)), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- Recover finite log utilities and one common probability measure. Each
constructed type has positive mass and finite log odds against the focal good. -/
theorem hasPriceCutFit_of_mass [Nonempty K] {s t : K → ℝ} {r : ℝ}
    (hr : 1 < r) (hs : ∀ k, 0 < s k) (z : I → ℝ) (x : I → K → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) (hx : ∀ i k, 0 < x i k)
    (h0 : ∀ k, ∑ i, x i k = s k)
    (h1 : ∀ k, ∑ i, x i k * z i = s k * priceCutMean s t r k)
    (hg : (∑ i, ∑ k, x i k / z i) = r - (r - 1) * ∑ k, s k) :
    HasPriceCutFit s t r := by
  let a (i : I) := ∑ k, x i k
  let w (i : I) := (a i / z i + (r - 1) * a i) / r
  let d (i : I) := w i - a i
  have hr0 : 0 < r := by linarith
  have ha (i : I) : 0 < a i := Finset.sum_pos (fun k _ ↦ hx i k) Finset.univ_nonempty
  have hd (i : I) : 0 < d i := (priceCut_row (ha i) (hz i) hr).1
  have hw (i : I) : 0 < w i := (ha i).trans (sub_pos.mp (hd i))
  have hsum : ∑ i, a i = ∑ k, s k := by
    unfold a
    rw [Finset.sum_comm]
    simp_rw [h0]
  have hmass : ∑ i, w i = 1 := by
    have hc : (∑ i, a i / z i) = r - (r - 1) * ∑ k, s k := by
      simpa only [a, Finset.sum_div] using hg
    unfold w
    rw [← Finset.sum_div, Finset.sum_add_distrib, hc, ← Finset.mul_sum, hsum,
      sub_add_cancel, div_self hr0.ne']
  let v (i : I) (k : K) := Real.log (x i k / d i)
  have he (i : I) (k : K) : Real.exp (v i k) = x i k / d i :=
    Real.exp_log (div_pos (hx i k) (hd i))
  have hv (i : I) : ∑ k, Real.exp (v i k) = a i / d i := by
    simp only [he, a, Finset.sum_div]
  have hp (i : I) (k : K) : w i * typeChoice v 0 i k = x i k := by
    simp only [typeChoice, Pi.zero_apply, zero_add, he, ← Finset.sum_div]
    change w i * (x i k / d i / (1 + a i / d i)) = x i k
    have hh : 1 + a i / d i = w i / d i := by
      rw [← div_self (hd i).ne', ← add_div, show d i + a i = w i from sub_add_cancel _ _]
    rw [hh, div_div_div_cancel_right₀ (hd i).ne', mul_div_cancel₀ _ (hw i).ne']
  have hq (i : I) (k : K) :
      w i * typeChoice v (fun _ ↦ -Real.log r) i k =
        (x i k + (r - 1) * (x i k * z i)) / r := by
    rw [typeChoice_priceCut v i hr0, hv, he]
    have hu : r + a i / d i = (r * d i + a i) / d i := by
      rw [add_div, mul_div_cancel_right₀ _ (hd i).ne']
    rw [hu, div_div_div_cancel_right₀ (hd i).ne']
    have hd0 : 0 < r * d i + a i := add_pos (mul_pos hr0 (hd i)) (ha i)
    have hid : w i * r = (r * d i + a i) * (1 + (r - 1) * z i) :=
      (priceCut_row (ha i) (hz i) hr).2.2
    rw [← mul_div_assoc, div_eq_div_iff hd0.ne' hr0.ne']
    calc
      _ = w i * r * x i k := by ring
      _ = _ := by rw [hid]; ring
  let _ : MeasurableSpace I := ⊤
  have _ : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  let f : FinDist I := ⟨w, fun i ↦ (hw i).le, hmass⟩
  have hav (δ : K → ℝ) (k : K) :
      blpShare f.toMeasure v δ k = ∑ i, w i * typeChoice v δ i k := by
    change (∫ i, typeChoice v δ i k ∂f.toMeasure) = _
    rw [← FinDist.expect_eq_integral, FinDist.expect_eq_sum]
    rfl
  refine ⟨I, inferInstance, f.toMeasure, inferInstance, v,
    fun k ↦ (measurable_of_finite _).aemeasurable, ?_, ?_⟩
  · funext k
    simp only [hav, hp, h0]
  · funext k
    simp only [hav, hq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, h0, ← Finset.mul_sum, h1,
      priceCutMean_spec hr hs]

end MathEconLib.Examples.Econometrics.DemandInversion
