/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sustainable launch flows with quadratic debris feedback

A fixed launch program adds L units per period. The inherited stock x contributes
(1 - 2kh)x through retention and kx² through fragmentation. Each period the
agency can remove up to C units after inflow, with no banking. Excess capacity
goes unused. We ask for bounded stock at all dates, with no prescribed ceiling.

The parameterization puts peak natural net clearance at h. This deterministic
example studies a stylized stock law, without calibrating a physical collision model.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Competition.OrbitalCascade

variable (k h L C x : ℝ)

/-- Stock before removal on a date starting at x. -/
def gross : ℝ := (1 - 2 * k * h) * x + k * x ^ 2 + L

/-- The operator may vary removal each period, subject to capacity and available stock. -/
def sustainable : Prop :=
  ∃ s : ℕ → ℝ, s 0 = x ∧ (∃ M, ∀ t, s t ≤ M) ∧
    ∀ t, 0 ≤ s (t + 1) ∧ gross k h L (s t) - C ≤ s (t + 1) ∧ s (t + 1) ≤ gross k h L (s t)

/-- Largest sustainable net inflow given inherited stock x. -/
def threshold : ℝ := k * h ^ 2 - k * (max h x - h) ^ 2

/-- Net stock drift before cleanup in terms of distance from peak clearance. -/
theorem drift :
    gross k h L x - x = L - k * h ^ 2 + k * (x - h) ^ 2 := by
  unfold gross
  ring

/-- Even full cleanup cannot prevent at least linear growth above the threshold. -/
theorem escape (hk : 0 ≤ k) (hex : threshold k h x < L - C)
    (s : ℕ → ℝ) (hs : s 0 = x) (hc : ∀ t, gross k h L (s t) - C ≤ s (t + 1)) (n : ℕ) :
    x + n * (L - C - threshold k h x) ≤ s n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    have hx : x ≤ s n := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hex.le)]
    have sq : (max h x - h) ^ 2 ≤ (s n - h) ^ 2 := by
      rcases le_total h x with h₁ | h₁
      · rw [max_eq_right h₁]
        nlinarith
      · rw [max_eq_left h₁, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
    rw [Nat.cast_succ]
    unfold threshold at ih ⊢
    linarith [hc n, drift k h L (s n), mul_le_mul_of_nonneg_left sq hk]

/-- The bound is attained by using as much cleanup capacity as possible each period. -/
theorem sustainable_iff (hk : 0 ≤ k) (hr : 0 ≤ 1 - 2 * k * h)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (hx : 0 ≤ x) :
    sustainable k h L C x ↔ L - C ≤ threshold k h x := by
  constructor
  · rintro ⟨s, hs, ⟨M, hM⟩, ha⟩
    by_contra! he
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - x) / (L - C - threshold k h x))
    have hn' := (div_lt_iff₀ (sub_pos.mpr he)).mp hn
    linarith [escape k h L C x hk he s hs (fun t ↦ (ha t).2.1) n, hM n]
  · intro hbound
    let s : ℕ → ℝ := Nat.rec x (fun _ y ↦ max 0 (gross k h L y - C))
    have step (t : ℕ) : s (t + 1) = max 0 (gross k h L (s t) - C) := rfl
    have inv (t : ℕ) : 0 ≤ s t ∧ s t ≤ max h x := by
      induction t with
      | zero => exact ⟨hx, le_max_right _ _⟩
      | succ t ih =>
        rw [step]
        refine ⟨le_max_left _ _, max_le (hx.trans (le_max_right _ _)) ?_⟩
        have hm : gross k h L (s t) ≤ gross k h L (max h x) := by
          unfold gross
          exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left ih.2 hr)
            (mul_le_mul_of_nonneg_left (by nlinarith [ih.1, ih.2]) hk)) _
        unfold threshold at hbound
        linarith [drift k h L (max h x)]
    refine ⟨s, rfl, ⟨max h x, fun t ↦ (inv t).2⟩, fun t ↦ ?_⟩
    rw [step]
    exact ⟨le_max_left _ _, le_max_right _ _, max_le
      (add_nonneg (add_nonneg (mul_nonneg hr (inv t).1) (mul_nonneg hk (sq_nonneg _))) hl)
      (sub_le_self _ hc)⟩

/-- If H is the upper steady stock under full cleanup, an initial intervention
must remove at least the excess over H. Equality suffices. -/
theorem rescue_iff (H u : ℝ) (hk : 0 < k) (hr : 0 ≤ 1 - 2 * k * h)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (hu : 0 ≤ u) (hx : u ≤ x) (hH : h ≤ H)
    (he : L - C = k * h ^ 2 - k * (H - h) ^ 2) :
    sustainable k h L C (x - u) ↔ max 0 (x - H) ≤ u := by
  rw [sustainable_iff _ _ _ _ _ hk.le hr hl hc (sub_nonneg.mpr hx), he, threshold,
    sub_le_sub_iff_left, mul_le_mul_iff_right₀ hk, max_le_iff]
  have hm := le_max_left h (x - u)
  constructor
  · intro hs
    have hle : max h (x - u) ≤ H := by nlinarith
    exact ⟨hu, by linarith [le_max_right h (x - u)]⟩
  · rintro ⟨_, hxu⟩
    have hle : max h (x - u) ≤ H := max_le hH (by linarith)
    nlinarith

/-- Above the upper steady stock, one period of delay increases the required
rescue by exactly the excess stock drift, even with full routine cleanup. -/
theorem delay (H : ℝ) (hk : 0 < k) (hH : h ≤ H) (hx : H < x)
    (he : L - C = k * h ^ 2 - k * (H - h) ^ 2) :
    x < gross k h L x - C ∧
    (gross k h L x - C - H) - (x - H) = k * (x - H) * (x + H - 2 * h) := by
  have eq : gross k h L x - C - x = k * (x - H) * (x + H - 2 * h) := by
    unfold gross
    linarith
  have hp := mul_pos (mul_pos hk (sub_pos.mpr hx)) (by linarith : 0 < x + H - 2 * h)
  constructor <;> linarith

/-- Compare the minimum rescue bills at constant positive unit cost. Even with
discounting, immediate action is cheaper exactly above this growth threshold.
No interim damage or separate cost for routine capacity is counted here. -/
theorem earlier_cheaper_iff (H cost β : ℝ) (hk : 0 < k) (hH : h ≤ H) (hx : H < x)
    (hc : 0 < cost) (he : L - C = k * h ^ 2 - k * (H - h) ^ 2) :
    cost * (x - H) < β * (cost * (gross k h L x - C - H)) ↔
      1 < β * (1 + k * (x + H - 2 * h)) := by
  have hd := (delay k h L C x H hk hH hx he).2
  have factor : gross k h L x - C - H = (x - H) * (1 + k * (x + H - 2 * h)) := by
    linarith
  rw [factor]
  have hp := mul_pos hc (sub_pos.mpr hx)
  constructor
  · intro hlt
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_right hle hp.le]
  · intro hlt
    linarith [mul_lt_mul_of_pos_right hlt hp]

/-- A unit rescue works today. Tomorrow it falls short by a quarter. -/
theorem missed_window :
    sustainable (1 / 4) 1 (1 / 4) 0 (2 - 1) ∧
    ¬ sustainable (1 / 4) 1 (1 / 4) 0 (gross (1 / 4) 1 (1 / 4) 2 - 1) ∧
    sustainable (1 / 4) 1 (1 / 4) 0 (gross (1 / 4) 1 (1 / 4) 2 - 5 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [sustainable_iff _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [gross])] <;> norm_num [gross, threshold]

end MathEconLibExamples.Competition.OrbitalCascade
