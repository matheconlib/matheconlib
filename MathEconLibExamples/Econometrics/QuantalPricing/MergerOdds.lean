/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing optimization noise using known profits and observed odds

Here `τ` is noise measured in profit units, so lower positive `τ` means higher
precision `1 / τ`. Each regime has its own finite menu, profit table, and observed
probability vector. Thus neither a common menu nor a common actor is required.

The identification statements condition on known profit contrasts and exact logit
fits. In an application, demand, costs, and the maintained opponent distribution
must justify those contrasts in common profit units. Observing a single realized
price does not supply the required probabilities. Causal attribution of a change
in precision to a merger requires additional evidence.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The normalization cancels in the log odds of two fitted options. -/
theorem fitted_logOdds_equation [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (u p : A → ℝ) (hfit : p = response τ u) (a b : A) :
    τ * (Real.log (p a) - Real.log (p b)) = u a - u b := by
  subst p
  rw [mul_sub, log_response hτ, log_response hτ]
  ring

/-- A known nonzero profit contrast identifies noise from two choice probabilities.
Positivity of the contrast is unnecessary for this recovery formula. -/
theorem noise_eq_profitGap_div_logOdds [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (u p : A → ℝ) (hfit : p = response τ u) (a b : A) (hgap : u a ≠ u b) :
    τ = (u a - u b) / (Real.log (p a) - Real.log (p b)) := by
  have heq := fitted_logOdds_equation hτ u p hfit a b
  have hlog : Real.log (p a) - Real.log (p b) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hgap (sub_eq_zero.mp heq.symm)
  exact (eq_div_iff hlog).mpr heq

/-- Higher-profit options have strictly positive log odds under a positive-noise fit. -/
theorem fitted_logOdds_pos [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (u p : A → ℝ) (hfit : p = response τ u) (a b : A) (hgap : u b < u a) :
    0 < Real.log (p a) - Real.log (p b) := by
  have heq := fitted_logOdds_equation hτ u p hfit a b
  exact (mul_pos_iff_of_pos_left hτ).mp (heq.symm ▸ sub_pos.mpr hgap)

/-- Exact observable comparison of noise across two regimes. The selected options
are oriented to have strictly positive known profit contrasts in both regimes.
Menus, profit functions, and decision makers may differ. Lower post-regime noise
means higher precision, conditional on both maintained logit fits. -/
theorem noise_decrease_iff_observed_cross_product [Nonempty A] [Nonempty B]
    {τpre τpost : ℝ} (hpre : 0 < τpre) (hpost : 0 < τpost)
    (upre ppre : A → ℝ) (upost ppost : B → ℝ)
    (hfitpre : ppre = response τpre upre) (hfitpost : ppost = response τpost upost)
    (apre bpre : A) (apost bpost : B)
    (hgappre : upre bpre < upre apre) (hgappost : upost bpost < upost apost) :
    τpost < τpre ↔
      (upost apost - upost bpost) * (Real.log (ppre apre) - Real.log (ppre bpre)) <
        (upre apre - upre bpre) * (Real.log (ppost apost) - Real.log (ppost bpost)) := by
  have hepre := fitted_logOdds_equation hpre upre ppre hfitpre apre bpre
  have hepost := fitted_logOdds_equation hpost upost ppost hfitpost apost bpost
  have hlpre := fitted_logOdds_pos hpre upre ppre hfitpre apre bpre hgappre
  have hlpost := fitted_logOdds_pos hpost upost ppost hfitpost apost bpost hgappost
  rw [← hepre, ← hepost]
  have hprod := mul_pos hlpre hlpost
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hprod
    nlinarith only [hm]
  · intro h
    have hm : τpost * ((Real.log (ppre apre) - Real.log (ppre bpre)) *
        (Real.log (ppost apost) - Real.log (ppost bpost))) <
        τpre * ((Real.log (ppre apre) - Real.log (ppre bpre)) *
        (Real.log (ppost apost) - Real.log (ppost bpost))) := by
      nlinarith only [h]
    exact lt_of_mul_lt_mul_right hm hprod.le

/-- If every option has the same profit, its logit probability is uniform at every
noise level. Even complete choice probabilities then contain no noise information. -/
theorem response_uniform_of_all_profits_tied [Nonempty A] (u : A → ℝ)
    (htied : ∀ a b, u a = u b) (τ : ℝ) (a : A) :
    response τ u a = 1 / (Fintype.card A : ℝ) := by
  have hu : u = fun _ => u a := funext fun b => htied b a
  rw [hu]
  simp only [response, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [Real.exp_ne_zero]

/-- Complete observational equivalence under tied profits, including distinct
positive noise levels. -/
theorem response_eq_of_all_profits_tied [Nonempty A] (u : A → ℝ)
    (htied : ∀ a b, u a = u b) (τ σ : ℝ) :
    response τ u = response σ u := by
  funext a
  rw [response_uniform_of_all_profits_tied u htied,
    response_uniform_of_all_profits_tied u htied]

/-- Tied profits make the mapping from strictly positive noise to the full
probability vector noninjective. -/
theorem noise_not_identified_of_all_profits_tied [Nonempty A] (u : A → ℝ)
    (htied : ∀ a b, u a = u b) :
    ¬ Function.Injective (fun τ : {τ : ℝ // 0 < τ} => response τ.val u) := by
  intro hinj
  have h := hinj (a₁ := ⟨1, by norm_num⟩) (a₂ := ⟨2, by norm_num⟩)
    (response_eq_of_all_profits_tied u htied 1 2)
  have heq := congrArg Subtype.val h
  norm_num at heq

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
