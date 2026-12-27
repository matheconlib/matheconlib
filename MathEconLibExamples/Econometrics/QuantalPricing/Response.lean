/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sharp Lipschitz bound for a finite logit response

We use the full sum of absolute differences, twice total variation. The
proof combines a scalar log inequality with finite Cauchy–Schwarz and
centering. No lower bound on the probabilities is required.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {A : Type*} [Fintype A]

/-- A probability vector. -/
def Simplex (p : A → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Twice total variation on probability vectors. -/
def gap (p q : A → ℝ) := ∑ a, |p a - q a|

lemma gap_nonneg (p q : A → ℝ) : 0 ≤ gap p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma gap_eq_zero {p q : A → ℝ} : gap p q = 0 ↔ p = q := by
  constructor
  · intro h
    funext a
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (p i - q i))).mp h a
        (Finset.mem_univ _)))
  · rintro rfl
    simp [gap]

/-- Center a payoff function before comparing two lotteries. -/
theorem expectation_le [Nonempty A] {p q u : A → ℝ} (hp : Simplex p) (hq : Simplex q)
    {C : ℝ} (hu : ∀ a b, u a - u b ≤ C) :
    ∑ a, (p a - q a) * u a ≤ C / 2 * gap p q := by
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  let k := u b + C / 2
  have hz : (∑ a, (p a - q a) * k) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, zero_mul]
  have he : (∑ a, (p a - q a) * u a) = ∑ a, (p a - q a) * (u a - k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  rw [he, gap, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hx : |u a - k| ≤ C/2 := by
    dsimp [k]
    exact abs_le.mpr ⟨by linarith [hb a ha], by linarith [hu a b]⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm (C/2)]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private lemma log_lower {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    2 * (x-y) / (x+y) ≤ Real.log x - Real.log y := by
  have hx := hy.trans_le h
  have hh := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr h) hy.le)
  rw [show 1 + (x - y) / y = x / y by field_simp; ring, Real.log_div hx.ne' hy.ne'] at hh
  refine le_trans (le_of_eq ?_) hh
  have ha : 0 < (x-y)/y + 2 := by positivity
  field_simp
  ring

private lemma log_quad {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x-y|^2 / ((x+y)/2) ≤ (x-y) * (Real.log x - Real.log y) := by
  rw [sq_abs]
  rcases le_total y x with h | h
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_lower hy h) (sub_nonneg.mpr h))
    field_simp
  · have he := mul_le_mul_of_nonneg_left (log_lower hx h) (sub_nonneg.mpr h)
    rw [show (x-y) * (Real.log x - Real.log y) =
      (y-x) * (Real.log y - Real.log x) by ring]
    refine le_trans (le_of_eq ?_) he
    field_simp
    ring

theorem entropy_bound {p q : A → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp₁ : ∑ a, p a = 1) (hq₁ : ∑ a, q a = 1) :
    gap p q ^ 2 ≤ ∑ a, (p a - q a) * (Real.log (p a) - Real.log (q a)) := by
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun a ↦ |p a - q a|)
    (g := fun a ↦ (p a + q a)/2) (fun a _ ↦ half_pos (add_pos (hp a) (hq a)))
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp₁, hq₁,
    show ((1:ℝ)+1)/2 = 1 by norm_num, div_one] at h
  exact h.trans (Finset.sum_le_sum fun a _ ↦ log_quad (hp a) (hq a))

/-- Logit with noise measured in units of profit. -/
def response (τ : ℝ) (u : A → ℝ) (a : A) :=
  Real.exp (u a / τ) / ∑ b, Real.exp (u b / τ)

variable [Nonempty A]

theorem denominator_pos (τ : ℝ) (u : A → ℝ) : 0 < ∑ a, Real.exp (u a / τ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem response_pos (τ : ℝ) (u : A → ℝ) (a : A) : 0 < response τ u a :=
  div_pos (Real.exp_pos _) (denominator_pos τ u)

theorem response_simplex (τ : ℝ) (u : A → ℝ) : Simplex (response τ u) := by
  refine ⟨fun a ↦ (response_pos τ u a).le, ?_⟩
  unfold response
  rw [← Finset.sum_div, div_self (denominator_pos τ u).ne']

theorem log_response {τ : ℝ} (ht : 0 < τ) (u : A → ℝ) (a : A) :
    τ * Real.log (response τ u a) = u a - τ * Real.log (∑ b, Real.exp (u b / τ)) := by
  rw [response, Real.log_div (Real.exp_pos _).ne' (denominator_pos τ u).ne',
    Real.log_exp, mul_sub, mul_div_cancel₀ _ ht.ne']

/-- A payoff-difference bound C yields total variation at most C / (4τ). -/
theorem response_bound {τ : ℝ} (ht : 0 < τ) {u v : A → ℝ} {C : ℝ}
    (h : ∀ a b, (u a - u b) - (v a - v b) ≤ C) :
    2 * τ * gap (response τ u) (response τ v) ≤ C := by
  let p := response τ u
  let q := response τ v
  have hp := response_simplex τ u
  have hq := response_simplex τ v
  let d := fun a ↦ τ * (Real.log (p a) - Real.log (q a))
  have hd (a b : A) : d a - d b ≤ C := by
    dsimp [d, p, q]
    simp only [mul_sub, log_response ht]
    linarith only [h a b]
  have h₁ := mul_le_mul_of_nonneg_left
    (entropy_bound (response_pos τ u) (response_pos τ v) hp.2 hq.2) ht.le
  rw [Finset.mul_sum] at h₁
  have h₂ : τ * gap p q ^ 2 ≤ C / 2 * gap p q := by
    refine h₁.trans (le_trans (le_of_eq ?_) (expectation_le hp hq hd))
    apply Finset.sum_congr rfl
    intro a _
    dsimp [d, p, q]
    ring
  change 2 * τ * gap p q ≤ C
  rcases (gap_nonneg p q).eq_or_lt with he | he
  · rw [← he, mul_zero]
    obtain ⟨a⟩ := ‹Nonempty A›
    simpa using h a a
  · apply le_of_mul_le_mul_right _ he
    nlinarith only [h₂]

end MathEconLib.Examples.Econometrics.QuantalPricing
