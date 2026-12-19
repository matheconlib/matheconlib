/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Gini coefficient of a finite distribution

Let `d : FinDist α` and `f : α → ℝ` with mean `μ = d.expect f`. The Gini coefficient is one minus
twice the area under the Lorenz curve, `d.gini f = 1 - 2 ∫₀¹ d.lorenz f p dp`. For `μ ≠ 0` it is
the weighted mean absolute difference divided by twice the mean,
`(∑ a, ∑ b, d a * d b * |f a - f b|) / (2 * μ)` (`gini_eq_sum_abs`).

The bottom mass is a sum of one ramp per outcome: outcome `a` enters linearly between the mass
strictly below `f a` and the mass weakly below it, its share of the tie being proportional to its
weight (`bottomMass_eq_sum_ramp`). The ramps need no sorting of the outcomes, and each integrates
in closed form (`integral_bottomMass`).

## Main definitions

* `FinDist.gini`: One minus twice the area under the Lorenz curve.

## Main statements

* `FinDist.probEvent_le_eq_add`: Weak mass below a value is strict mass below plus mass at it.
* `FinDist.bottomMass_eq_sum_ramp`: The bottom mass on `[0, 1]` as a sum of ramps.
* `FinDist.integral_bottomMass`: The area under the bottom mass.
* `FinDist.gini_eq_sum_abs`: The pairwise form of the Gini coefficient.
* `FinDist.gini_smul_of_pos`: Positive rescaling leaves the Gini coefficient unchanged.

## Tags

Gini coefficient, Lorenz curve, inequality, mean absolute difference, finite distribution
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

/-- The Gini coefficient: one minus twice the area under the Lorenz curve on `[0, 1]`.

The usual reading as a measure of relative inequality assumes nonnegative payoffs and a positive
mean. At zero mean the Lorenz curve is identically zero and this definition returns `1`, the
all-zero distribution included. -/
noncomputable def gini : ℝ :=
  1 - 2 * ∫ p in (0 : ℝ)..1, d.lorenz f p

/-- The mass weakly below `x` splits into the mass strictly below it and the mass at it. -/
theorem probEvent_le_eq_add (x : ℝ) :
    d.probEvent {b | f b ≤ x} = d.probEvent {b | f b < x} + d.probEvent {b | f b = x} := by
  rw [probEvent_eq_sum_ite, probEvent_eq_sum_ite, probEvent_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  rcases lt_trichotomy (f b) x with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, lt_asymm h, h.ne']

/-- **The bottom mass as a sum of ramps.** On `[0, 1]`, outcome `a` contributes `d a * f a`
times a ramp rising from `0` at the mass strictly below `f a` to `1` at the mass weakly below it,
when the value `f a` has positive total mass. If that mass is zero, the two endpoints coincide and
the contribution is zero. Outcomes tied at a value enter together, each in proportion to its
weight. -/
theorem bottomMass_eq_sum_ramp {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    d.bottomMass f p = ∑ a, d a * f a *
      ((max (p - d.probEvent {b | f b < f a}) 0 - max (p - d.probEvent {b | f b ≤ f a}) 0) /
        d.probEvent {b | f b = f a}) := by
  obtain ⟨t, hl, hu⟩ := d.exists_bottomMass_cutoff f hp
  rw [d.bottomMass_cutoff_eq f hl hu]
  have hsplit := d.probEvent_le_eq_add f t
  have hterm (a : α) : d a * f a *
      ((max (p - d.probEvent {b | f b < f a}) 0 - max (p - d.probEvent {b | f b ≤ f a}) 0) /
        d.probEvent {b | f b = f a}) =
      (if f a < t then d a * f a else 0) +
        (if f a = t then d a * (t * ((p - d.probEvent {b | f b < t}) /
          d.probEvent {b | f b = t})) else 0) := by
    have hLU : d.probEvent {b | f b < f a} ≤ d.probEvent {b | f b ≤ f a} :=
      d.probEvent_mono fun b hb ↦ by
        rw [Set.mem_ofPred_eq] at hb ⊢; exact le_of_lt hb
    have hsa := d.probEvent_le_eq_add f (f a)
    rcases lt_trichotomy (f a) t with h | h | h
    · have hU : d.probEvent {b | f b ≤ f a} ≤ p :=
        (d.probEvent_mono fun b hb ↦ by
        rw [Set.mem_ofPred_eq] at hb ⊢; exact lt_of_le_of_lt hb h).trans hl
      have h1 : max (p - d.probEvent {b | f b < f a}) 0 = p - d.probEvent {b | f b < f a} :=
        max_eq_left (by linarith)
      have h2 : max (p - d.probEvent {b | f b ≤ f a}) 0 = p - d.probEvent {b | f b ≤ f a} :=
        max_eq_left (by linarith)
      have h3 : p - d.probEvent {b | f b < f a} - (p - d.probEvent {b | f b ≤ f a}) =
          d.probEvent {b | f b = f a} := by linarith
      rw [h1, h2, h3, ite_eq_left h, ite_eq_right h.ne, add_zero]
      by_cases hM : d.probEvent {b | f b = f a} = 0
      · have hd : d a = 0 :=
          le_antisymm (hM ▸ d.pmf_le_probEvent {b | f b = f a} rfl) (d.nonneg a)
        simp [hd]
      · rw [div_self hM, mul_one]
    · subst h
      have h1 : max (p - d.probEvent {b | f b < f a}) 0 = p - d.probEvent {b | f b < f a} :=
        max_eq_left (by linarith)
      have h2 : max (p - d.probEvent {b | f b ≤ f a}) 0 = 0 :=
        max_eq_right (by linarith)
      rw [h1, h2, ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
      ring
    · have hL : p ≤ d.probEvent {b | f b < f a} :=
        hu.trans (d.probEvent_mono fun b hb ↦ by
        rw [Set.mem_ofPred_eq] at hb ⊢; exact lt_of_le_of_lt hb h)
      have h1 : max (p - d.probEvent {b | f b < f a}) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (p - d.probEvent {b | f b ≤ f a}) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2, ite_eq_right (lt_asymm h), ite_eq_right h.ne']
      simp
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib]
  have htie : (∑ a, if f a = t then d a * (t * ((p - d.probEvent {b | f b < t}) /
      d.probEvent {b | f b = t})) else 0) = t * (p - d.probEvent {b | f b < t}) := by
    have hsum : (∑ a, if f a = t then d a * (t * ((p - d.probEvent {b | f b < t}) /
        d.probEvent {b | f b = t})) else 0) = d.probEvent {b | f b = t} *
          (t * ((p - d.probEvent {b | f b < t}) / d.probEvent {b | f b = t})) := by
      generalize t * ((p - d.probEvent {b | f b < t}) / d.probEvent {b | f b = t}) = c
      rw [probEvent_eq_sum_ite, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Set.mem_ofPred_eq]
      by_cases h : f a = t
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    rw [hsum]
    by_cases hz : d.probEvent {b | f b = t} = 0
    · have : p - d.probEvent {b | f b < t} = 0 := by linarith
      rw [hz, this]
      simp
    · field_simp
  have hlow : d.expect (fun a ↦ max (t - f a) 0) =
      t * d.probEvent {b | f b < t} - ∑ a, if f a < t then d a * f a else 0 := by
    rw [expect_eq_sum, probEvent_eq_sum_ite, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : f a < t
    · have hm : max (t - f a) 0 = t - f a := max_eq_left (by linarith)
      simp only [Set.mem_ofPred_eq, ite_eq_left h, hm, smul_eq_mul, pmf_eq_coe]
      ring
    · have hm : max (t - f a) 0 = 0 := max_eq_right (by linarith [not_lt.1 h])
      simp [h, hm]
  rw [htie, hlow]
  ring

/-- The area under the hinge `x ↦ max (x - c) 0` on `[0, 1]`, for `c ∈ [0, 1]`. -/
private theorem integral_max_sub_zero {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..1, max (x - c) 0 = (1 - c) ^ 2 / 2 := by
  have hcont : Continuous fun x : ℝ ↦ max (x - c) 0 :=
    (continuous_id'.sub continuous_const).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..c, max (x - c) 0 = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le h0] at hx
      exact max_eq_right (by linarith [hx.2])
  have e2 : ∫ x in c..1, max (x - c) 0 = ∫ x in c..1, (x - c) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le h1] at hx
      exact max_eq_left (by linarith [hx.1])
  rw [e1, e2, intervalIntegral.integral_zero,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Area under the bottom mass.** Outcome `a` contributes `d a * f a` times one minus the
average of the masses strictly and weakly below `f a`. -/
theorem integral_bottomMass :
    ∫ p in (0 : ℝ)..1, d.bottomMass f p = ∑ a, d a * f a *
      (1 - (d.probEvent {b | f b < f a} + d.probEvent {b | f b ≤ f a}) / 2) := by
  rw [intervalIntegral.integral_congr (g := fun p ↦ ∑ a, d a * f a *
      ((max (p - d.probEvent {b | f b < f a}) 0 - max (p - d.probEvent {b | f b ≤ f a}) 0) /
        d.probEvent {b | f b = f a})) fun p hp ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hp
      exact d.bottomMass_eq_sum_ramp f hp]
  have hc (c : ℝ) : Continuous fun x : ℝ ↦ max (x - c) 0 :=
    (continuous_id'.sub continuous_const).max continuous_const
  have hint : ∀ a ∈ (Finset.univ : Finset α), IntervalIntegrable (fun x : ℝ ↦ d a * f a *
      ((max (x - d.probEvent {b | f b < f a}) 0 - max (x - d.probEvent {b | f b ≤ f a}) 0) /
        d.probEvent {b | f b = f a})) MeasureTheory.volume 0 1 := fun a _ ↦
    (continuous_const.mul (((hc _).sub (hc _)).div_const _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hL0 := d.probEvent_nonneg {b | f b < f a}
  have hU1 := d.probEvent_le_one {b | f b ≤ f a}
  have hLU : d.probEvent {b | f b < f a} ≤ d.probEvent {b | f b ≤ f a} :=
    d.probEvent_mono fun b hb ↦ by
        rw [Set.mem_ofPred_eq] at hb ⊢; exact le_of_lt hb
  have hsa := d.probEvent_le_eq_add f (f a)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _),
    integral_max_sub_zero hL0 (hLU.trans hU1), integral_max_sub_zero (hL0.trans hLU) hU1]
  by_cases hM : d.probEvent {b | f b = f a} = 0
  · have hd : d a = 0 := le_antisymm (hM ▸ d.pmf_le_probEvent {b | f b = f a} rfl) (d.nonneg a)
    simp [hd]
  · rw [hsa]
    field_simp
    ring

/-- **Pairwise form of the Gini coefficient.** When the mean is nonzero, the Gini coefficient is
the weighted mean absolute difference divided by twice the mean. -/
theorem gini_eq_sum_abs (hμ : d.expect f ≠ 0) :
    d.gini f = (∑ a, ∑ b, d a * d b * |f a - f b|) / (2 * d.expect f) := by
  have hI : ∫ p in (0 : ℝ)..1, d.lorenz f p =
      (∫ p in (0 : ℝ)..1, d.bottomMass f p) / d.expect f :=
    intervalIntegral.integral_div _ _
  -- `h a b` is the contribution of the pair `(a, b)` to `2 μ - 4 ∫ B`.
  let h : α → α → ℝ := fun a b ↦ d a * d b * f a *
    (2 * (if f b < f a then 1 else 0) + 2 * (if f b ≤ f a then 1 else 0) - 2)
  have hrow (a : α) : 2 * (d a * f a) - 4 * (d a * f a *
      (1 - (d.probEvent {b | f b < f a} + d.probEvent {b | f b ≤ f a}) / 2)) = ∑ b, h a b := by
    have hs : ∑ b, d b = 1 := d.sum_one
    have hL : d.probEvent {b | f b < f a} = ∑ b, d b * (if f b < f a then 1 else 0) := by
      rw [probEvent_eq_sum_ite]
      exact Finset.sum_congr rfl fun b _ ↦ by
        by_cases hb : f b < f a <;> simp [Set.mem_ofPred_eq, hb]
    have hU : d.probEvent {b | f b ≤ f a} = ∑ b, d b * (if f b ≤ f a then 1 else 0) := by
      rw [probEvent_eq_sum_ite]
      exact Finset.sum_congr rfl fun b _ ↦ by
        by_cases hb : f b ≤ f a <;> simp [Set.mem_ofPred_eq, hb]
    have hexp : ∑ b, h a b = d a * f a * (2 * ∑ b, d b * (if f b < f a then 1 else 0) +
        2 * ∑ b, d b * (if f b ≤ f a then 1 else 0) - 2 * ∑ b, d b) := by
      simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp, hL, hU, hs]
    ring
  have hpair (a b : α) : h a b + h b a = 2 * (d a * d b * |f a - f b|) := by
    simp only [h]
    rcases lt_trichotomy (f a) (f b) with hab | hab | hab
    · rw [ite_eq_right (lt_asymm hab), ite_eq_right hab.not_ge, ite_eq_left hab, ite_eq_left hab.le,
        abs_of_neg (sub_neg.2 hab)]
      ring
    · rw [hab]
      simp
    · rw [ite_eq_left hab, ite_eq_left hab.le, ite_eq_right (lt_asymm hab), ite_eq_right hab.not_ge,
        abs_of_pos (sub_pos.2 hab)]
      ring
  have hswap : (∑ a, ∑ b, h b a) = ∑ a, ∑ b, h a b := Finset.sum_comm
  have hD : ∑ a, ∑ b, d a * d b * |f a - f b| =
      2 * d.expect f - 4 * ∫ p in (0 : ℝ)..1, d.bottomMass f p := by
    have h2 : 2 * ∑ a, ∑ b, d a * d b * |f a - f b| = 2 * ∑ a, ∑ b, h a b := by
      calc 2 * ∑ a, ∑ b, d a * d b * |f a - f b|
          = ∑ a, ∑ b, (h a b + h b a) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ (hpair a b).symm
        _ = ∑ a, ∑ b, h a b + ∑ a, ∑ b, h b a := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * ∑ a, ∑ b, h a b := by rw [hswap]; ring
    have hH : ∑ a, ∑ b, h a b = 2 * d.expect f - 4 * ∫ p in (0 : ℝ)..1, d.bottomMass f p := by
      rw [integral_bottomMass, expect_eq_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← hrow a, smul_eq_mul, pmf_eq_coe]
    linarith
  rw [gini, hI, hD]
  field_simp
  ring

/-- Multiplying every payoff by the same positive constant leaves the Gini coefficient unchanged.
This includes the zero-mean case, where both coefficients are `1`. -/
theorem gini_smul_of_pos {c : ℝ} (hc : 0 < c) : d.gini (c • f) = d.gini f := by
  have hmean : d.expect (c • f) = c * d.expect f := by
    rw [expect_smul, smul_eq_mul]
  by_cases hμ : d.expect f = 0
  · simp [gini, lorenz, hmean, hμ]
  · have hscaled : d.expect (c • f) ≠ 0 := hmean ▸ mul_ne_zero hc.ne' hμ
    rw [d.gini_eq_sum_abs (c • f) hscaled, d.gini_eq_sum_abs f hμ, hmean]
    have hnum : (∑ a, ∑ b, d a * d b * |(c • f) a - (c • f) b|) =
        c * ∑ a, ∑ b, d a * d b * |f a - f b| := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc]
      ring
    rw [hnum]
    field_simp [hc.ne', hμ]

end MathEconLib.Probability.FinDist
