/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative convergence of simultaneous logit responses

A weighted row bound on pure payoff differences gives an explicit contraction
factor. Simultaneous responses then have geometric error, and their observable
response residual bounds distance to the unique equilibrium.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {I : Type*} [Fintype I] [Nonempty I] {A : I → Type*}
  [∀ i, Fintype (A i)]

theorem radius_nonneg {w : I → ℝ} (hw : ∀ i, 0 < w i) (p q : Profile A) :
    0 ≤ radius w p q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (div_nonneg (gap_nonneg (p i) (q i)) (hw i).le).trans
    (Finset.le_sup' (fun j ↦ gap (p j) (q j) / w j) (Finset.mem_univ i))

theorem gap_le_radius_mul {w : I → ℝ} (hw : ∀ i, 0 < w i)
    (p q : Profile A) (i : I) : gap (p i) (q i) ≤ radius w p q * w i :=
  (div_le_iff₀ (hw i)).mp
    (Finset.le_sup' (fun j ↦ gap (p j) (q j) / w j) (Finset.mem_univ i))

theorem radius_triangle {w : I → ℝ} (hw : ∀ i, 0 < w i) (p q r : Profile A) :
    radius w p r ≤ radius w p q + radius w q r := by
  apply Finset.sup'_le
  intro i _
  apply (div_le_iff₀ (hw i)).mpr
  have h : gap (p i) (r i) ≤ gap (p i) (q i) + gap (q i) (r i) := by
    unfold gap
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ abs_sub_le (p i a) (q i a) (r i a)
  calc
    _ ≤ gap (p i) (q i) + gap (q i) (r i) := h
    _ ≤ radius w p q * w i + radius w q r * w i :=
      add_le_add (gap_le_radius_mul hw p q i) (gap_le_radius_mul hw q r i)
    _ = _ := by ring

variable [DecidableEq I] [∀ i, Nonempty (A i)]
  {U : Payoff A} {τ w : I → ℝ} {C : I → I → ℝ} {κ : ℝ}
  (ht : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
  (hC : ∀ i a b, BoundedDiff (fun x ↦ U i a x - U i b x) (C i))
  (hrow : ∀ i, ∑ j, C i j * w j ≤ κ * (4 * τ i * w i))

include ht hw hc hC hrow in
/-- The payoff certificate gives a quantitative weighted-radius bound. -/
theorem reply_radius_le {p q : Profile A}
    (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i)) :
    radius w (reply U τ p) (reply U τ q) ≤ κ * radius w p q := by
  apply Finset.sup'_le
  intro i _
  apply (div_le_iff₀ (hw i)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2 * τ i from mul_pos (by norm_num) (ht i))
  calc
    _ ≤ ∑ j, C i j / 2 * gap (p j) (q j) := reply_bound ht hC hp hq i
    _ ≤ (∑ j, C i j * w j) * (radius w p q / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (gap_le_radius_mul hw p q j)
        (div_nonneg (hc i j) (by norm_num))).trans_eq ?_
      ring
    _ ≤ (κ * (4 * τ i * w i)) * (radius w p q / 2) :=
      mul_le_mul_of_nonneg_right (hrow i) (div_nonneg (radius_nonneg hw p q) (by norm_num))
    _ = _ := by ring

omit [Nonempty I] in
/-- Every simultaneous iterate remains a probability profile. -/
theorem iterate_reply_simplex {p : Profile A} (hp : ∀ i, Simplex (p i))
    (n : ℕ) : ∀ i, Simplex ((reply U τ)^[n] p i) := by
  cases n with
  | zero => exact hp
  | succ n => rw [Function.iterate_succ_apply']; exact reply_simplex U τ _

include ht hw hc hC hrow in
/-- Error after n simultaneous updates is at most κ^n times the initial error. -/
theorem reply_iterate_error (hk : 0 ≤ κ) {p q : Profile A}
    (hp : ∀ i, Simplex (p i)) (hq : reply U τ q = q) (n : ℕ) :
    radius w ((reply U τ)^[n] p) q ≤ κ ^ n * radius w p q := by
  have hqs : ∀ i, Simplex (q i) := by rw [← hq]; exact reply_simplex U τ q
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hq]
    calc
      _ ≤ κ * radius w ((reply U τ)^[n] p) q :=
        reply_radius_le ht hw hc hC hrow (iterate_reply_simplex hp n) hqs
      _ ≤ κ * (κ ^ n * radius w p q) := mul_le_mul_of_nonneg_left ih hk
      _ = _ := by rw [hq, pow_succ]; ring

include ht hw hc hC hrow in
/-- A posteriori error bound from a simplex profile's response residual. -/
theorem reply_residual_error (hk : κ < 1) {p q : Profile A}
    (hp : ∀ i, Simplex (p i)) (hq : reply U τ q = q) :
    radius w p q ≤ radius w p (reply U τ p) / (1 - κ) := by
  have hqs : ∀ i, Simplex (q i) := by rw [← hq]; exact reply_simplex U τ q
  have h := radius_triangle hw p (reply U τ p) q
  have hb := reply_radius_le ht hw hc hC hrow hp hqs
  rw [hq] at hb
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  nlinarith only [h, hb]

include ht hw hc hC hrow in
/-- A factor below one implies existence and uniqueness by the compact-simplex theorem. -/
theorem existsUnique_reply_of_factor (hk : κ < 1) : ∃! p, reply U τ p = p := by
  apply existsUnique_reply ht hw hc hC
  intro i
  exact (hrow i).trans_lt (by nlinarith [mul_pos (ht i) (hw i)])

end MathEconLib.Examples.Econometrics.QuantalPricing
