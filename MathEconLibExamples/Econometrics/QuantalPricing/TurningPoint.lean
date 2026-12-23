/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Lambert
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# A one-point test for uniqueness

At the smaller critical point of the inverse-logit residual, a strictly positive
response residual is equivalent to uniqueness of the equilibrium pair.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- The lower turning point gives an exact test for uniqueness of the equilibrium pair. -/
theorem unique_pair_iff_turning_response {τ u : ℝ} (hτ : 0 < τ)
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hc : u * (1 - u) = 1 / slope τ) :
    (∃! p : ℝ × ℝ, IsQREPair τ p.1 p.2) ↔ u < highResponse τ u := by
  let b := slope τ
  let a := intercept τ
  let f := fun t : ℝ ↦ Real.log (1 - t) - Real.log t + a + b * t
  let d := fun t : ℝ ↦ b * (t - u) * (1 - u - t) / (t * (1 - t))
  have hb : 0 < b := by dsimp [b, slope]; positivity
  have hc' : b * u * (1 - u) = 1 := by
    have := (eq_div_iff hb.ne').mp hc
    dsimp [b] at *
    nlinarith
  have hresp (t : ℝ) : highResponse τ t = 1 / (1 + Real.exp (-(a + b * t))) := by
    rw [highResponse_eq_logistic, ← neg_sub (highProfit t), profit_difference]
    dsimp [a, b, intercept, slope]
    congr 3
    ring
  have hroot {t : ℝ} (ht : IsQREPair τ t t) : f t = 0 := by
    have he := ht.2.2.1
    rw [hresp] at he
    have hm := (eq_div_iff (by positivity)).mp he
    have he' : Real.exp (-(a + b * t)) = (1 - t) / t := by
      apply (eq_div_iff ht.1.1.ne').mpr
      nlinarith
    have hl := congrArg Real.log he'
    rw [Real.log_exp, Real.log_div (by linarith [ht.1.2]) ht.1.1.ne'] at hl
    dsimp [f]
    linarith
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f (d t) t := by
    have hn : 1 - t ≠ 0 := by linarith [ht.2]
    convert ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
      (by simpa using hn)).sub ((hasDerivAt_id t).log ht.1.ne')).add_const a |>.add
      ((hasDerivAt_id t).const_mul b) using 1 <;> (try funext s) <;> dsimp [f, d]
    field_simp [ht.1.ne', hn]
    nlinarith [hc']
  have hmvt {s t : ℝ} (hst : s < t) (hs : 0 < s) (ht : t < 1) :
      ∃ v ∈ Set.Ioo s t, d v * (t - s) = f t - f s := by
    obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope f d hst
      (fun v hv ↦ (hd v ⟨hs.trans_le hv.1, hv.2.trans_lt ht⟩).continuousAt.continuousWithinAt)
      (fun v hv ↦ hd v ⟨hs.trans hv.1, hv.2.trans ht⟩)
    exact ⟨v, hv, (eq_div_iff (sub_pos.mpr hst).ne').mp he⟩
  have hleft {t : ℝ} (ht : 0 < t) (htu : t < u) : d t ≤ 0 := by
    dsimp [d]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)) (by linarith [hu.2])
    · exact mul_nonneg ht.le (by linarith [hu.2])
  have hmiddle {t : ℝ} (hut : u < t) (htv : t < 1 - u) : 0 ≤ d t := by
    dsimp [d]
    exact div_nonneg (mul_nonneg (mul_nonneg hb.le (by linarith)) (by linarith))
      (mul_nonneg (by linarith [hu.1]) (by linarith [hu.1]))
  have hright {t : ℝ} (hvt : 1 - u < t) (ht : t < 1) : d t < 0 := by
    dsimp [d]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hb (by linarith [hu.2])) (by linarith))
      (mul_pos (by linarith [hu.2]) (by linarith))
  have hpair {t : ℝ} (ht : highResponse τ t = t) : IsQREPair τ t t := by
    have hi : t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← ht]
      exact ⟨highResponse_pos _ _, highResponse_lt_one _ _⟩
    exact ⟨hi, hi, ht.symm, ht.symm⟩
  constructor
  · intro hunique
    by_contra hn
    have hle : highResponse τ u ≤ u := le_of_not_gt hn
    let g := fun t : ℝ ↦ highResponse τ t - t
    have hg : Continuous g := (highResponse_continuous τ).sub continuous_id
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hu.1.le hg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g u) (g 0) from
        ⟨by dsimp [g]; linarith, by dsimp [g]; linarith [highResponse_pos τ 0]⟩)
    have hh : 1 / 2 < highResponse τ (1 / 2) := by
      rw [highResponse_eq_logistic]
      have he : Real.exp ((lowProfit (1 / 2) - highProfit (1 / 2)) / τ) < 1 := by
        apply Real.exp_lt_one_iff.mpr
        apply div_neg_of_neg_of_pos _ hτ
        norm_num [lowProfit, highProfit]
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) / 2 ≤ 1)
      hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 1) (g (1 / 2)) from
        ⟨by dsimp [g]; linarith [highResponse_lt_one τ 1], by dsimp [g]; linarith⟩)
    have he : (x, x) = (y, y) :=
      hunique.unique (hpair (sub_eq_zero.mp hfx)) (hpair (sub_eq_zero.mp hfy))
    have : x = y := congrArg Prod.fst he
    linarith [hx.2, hy.1, hu.2]
  · intro hpos
    have hfu : 0 < f u := by
      rw [hresp] at hpos
      have hm := (lt_div_iff₀ (by positivity)).mp hpos
      have he : Real.exp (-(a + b * u)) < (1 - u) / u := by
        apply (lt_div_iff₀ hu.1).mpr
        nlinarith
      have hl := Real.log_lt_log (Real.exp_pos _) he
      rw [Real.log_exp, Real.log_div (by linarith [hu.2]) hu.1.ne'] at hl
      dsimp [f]
      linarith
    have hloc {x : ℝ} (hx : IsQREPair τ x x) : 1 - u < x := by
      have hfx := hroot hx
      by_contra hn
      have hxv : x ≤ 1 - u := le_of_not_gt hn
      rcases lt_trichotomy x u with hxu | rfl | hux
      · obtain ⟨t, ht, he⟩ := hmvt hxu hx.1.1 (by linarith [hu.2])
        have := mul_nonpos_of_nonpos_of_nonneg (hleft (hx.1.1.trans ht.1) ht.2)
          (sub_pos.mpr hxu).le
        linarith
      · linarith
      · obtain ⟨t, ht, he⟩ := hmvt hux hu.1 hx.1.2
        have := mul_nonneg (hmiddle ht.1 (ht.2.trans_le hxv)) (sub_pos.mpr hux).le
        linarith
    have hsame {x y : ℝ} (hx : IsQREPair τ x x) (hy : IsQREPair τ y y) : x = y := by
      have hneq {s t : ℝ} (hs : IsQREPair τ s s) (ht : IsQREPair τ t t)
          (hst : s < t) : False := by
        obtain ⟨v, hv, he⟩ := hmvt hst hs.1.1 ht.1.2
        have := mul_neg_of_neg_of_pos (hright ((hloc hs).trans hv.1)
          (hv.2.trans ht.1.2)) (sub_pos.mpr hst)
        rw [hroot hs, hroot ht] at he
        linarith
      exact le_antisymm (le_of_not_gt (hneq hy hx)) (le_of_not_gt (hneq hx hy))
    obtain ⟨x, hx⟩ := exists_symmetric_qre τ
    refine ⟨(x, x), hx, ?_⟩
    rintro ⟨y, z⟩ hyz
    have he := qre_pair_symmetric hτ hyz
    dsimp at *
    subst z
    have hyx := hsame hyz hx
    exact Prod.ext hyx hyx

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
