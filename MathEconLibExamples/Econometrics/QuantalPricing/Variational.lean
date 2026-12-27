/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response

/-!
# The variational characterization of finite logit

For positive noise, finite logit is exactly the unique maximizer of expected
utility plus Shannon entropy on the entire simplex. The scalar log tangent
inequality proves global optimality and uniqueness, including deviations with
zero coordinates. Since `Real.log 0 = 0`, the entropy summand at zero is zero.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {A : Type*} [Fintype A]

/-- Expected utility minus noise times the sum of `p log p`. -/
def entropicValue (τ : ℝ) (u p : A → ℝ) : ℝ :=
  (∑ a, p a * u a) - τ * ∑ a, p a * Real.log (p a)

private lemma log_slack_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * (Real.log x - Real.log y) - x + y := by
  rcases hx.eq_or_lt with h | hx
  · rw [← h]
    simpa using hy.le
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    simp only [Real.log_div hy.ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
    nlinarith only [h]

private lemma log_slack_eq_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (Real.log x - Real.log y) - x + y = 0 ↔ x = y := by
  constructor
  · intro he
    by_contra hn
    rcases hx.eq_or_lt with h | hx
    · rw [← h] at he
      simp only [zero_mul, sub_zero, zero_add] at he
      exact hy.ne' he
    · have hr : y / x ≠ 1 := by
        intro h
        exact hn ((div_eq_one_iff_eq hx.ne').mp h).symm
      have h := mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hy hx) hr) hx
      simp only [Real.log_div hy.ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
      nlinarith only [h, he]
  · rintro rfl
    ring

variable [Nonempty A]

private lemma entropic_gap {τ : ℝ} (ht : 0 < τ) (u p : A → ℝ) (hp : Simplex p) :
    entropicValue τ u (response τ u) - entropicValue τ u p =
      τ * ∑ a, (p a * (Real.log (p a) - Real.log (response τ u a))
        - p a + response τ u a) := by
  have hs := (response_simplex τ u).2
  have he (q : A → ℝ) (hq : ∑ a, q a = 1) :
      entropicValue τ u q =
        τ * Real.log (∑ b, Real.exp (u b / τ)) -
          τ * ∑ a, q a * (Real.log (q a) - Real.log (response τ u a)) := by
    have hh (a : A) := log_response ht u a
    calc
      entropicValue τ u q = ∑ a, (q a * u a - τ * (q a * Real.log (q a))) := by
        simp only [entropicValue, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = ∑ a, (q a * (τ * Real.log (∑ b, Real.exp (u b / τ))) -
          τ * (q a * (Real.log (q a) - Real.log (response τ u a)))) := by
        apply Finset.sum_congr rfl
        intro a _
        have hh' := congrArg (fun z : ℝ ↦ q a * z) (hh a)
        nlinarith only [hh']
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul, Finset.mul_sum]
  rw [he _ hs, he _ hp.2]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hs]
  ring

/-- The logit lottery globally maximizes expected utility plus entropy. -/
theorem entropicValue_le {τ : ℝ} (ht : 0 < τ) (u p : A → ℝ) (hp : Simplex p) :
    entropicValue τ u p ≤ entropicValue τ u (response τ u) := by
  have h := Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) ↦
    log_slack_nonneg (hp.1 a) (response_pos τ u a))
  have hh := entropic_gap ht u p hp
  nlinarith only [mul_nonneg ht.le h, hh]

/-- Equality in the global entropy bound holds only at logit. -/
theorem entropicValue_eq_iff {τ : ℝ} (ht : 0 < τ) (u p : A → ℝ) (hp : Simplex p) :
    entropicValue τ u p = entropicValue τ u (response τ u) ↔ p = response τ u := by
  constructor
  · intro he
    have hh := entropic_gap ht u p hp
    rw [he, sub_self] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left ht.ne'
    funext a
    exact (log_slack_eq_zero (hp.1 a) (response_pos τ u a)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        log_slack_nonneg (hp.1 a) (response_pos τ u a))).mp hz a (Finset.mem_univ a))
  · rintro rfl
    rfl

/-- Positive-noise logit is exactly the unique entropy-regularized best response. -/
theorem entropic_best_iff {τ : ℝ} (ht : 0 < τ) (u p : A → ℝ) :
    (Simplex p ∧ ∀ q, Simplex q → entropicValue τ u q ≤ entropicValue τ u p) ↔
      p = response τ u := by
  constructor
  · rintro ⟨hp, hb⟩
    exact (entropicValue_eq_iff ht u p hp).mp
      (le_antisymm (entropicValue_le ht u p hp) (hb _ (response_simplex τ u)))
  · rintro rfl
    exact ⟨response_simplex τ u, fun q hq ↦ entropicValue_le ht u q hq⟩

omit [Nonempty A] in
/-- At zero noise, checking every pure action is equivalent to checking every lottery. -/
theorem entropic_zero_best_iff (u p : A → ℝ) :
    (Simplex p ∧ ∀ q, Simplex q → entropicValue 0 u q ≤ entropicValue 0 u p) ↔
      (Simplex p ∧ ∀ a, u a ≤ entropicValue 0 u p) := by
  classical
  constructor
  · rintro ⟨hp, hb⟩
    refine ⟨hp, fun a ↦ ?_⟩
    let q : A → ℝ := fun b ↦ if b = a then 1 else 0
    have hq : Simplex q := by
      constructor
      · intro b
        simp only [q]
        split <;> norm_num
      · simp [q]
    simpa [q, entropicValue] using hb q hq
  · rintro ⟨hp, hb⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hb a) (hq.1 a))
    rw [← Finset.sum_mul, hq.2, one_mul] at h
    simpa [entropicValue] using h

end MathEconLib.Examples.Econometrics.QuantalPricing
