/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Renewable environmental services

The stock is normalized to carrying capacity one. Logistic renewal is followed
by nonnegative pressure, with truncation at zero. Zero is absorbing. For a
constant pressure, survival at every finite date is equivalent to pressure not
exceeding the renewable capacity accessible from the initial stock. A finite
prefix of pressures uniformly above that capacity has an explicit failure date.
The economic model supplies environmental pressure and AI mitigation.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

def renewal (r R : ℝ) := r * R * (1 - R)

def stockNext (r R D : ℝ) := max 0 (R + renewal r R - D)

def capacity (r R : ℝ) := renewal r (min R (1 / 2))

/-- The ecological trajectory, with pressure chosen at the parent date. -/
def stockPath (r R₀ : ℝ) (pressure : ℕ → ℝ) : ℕ → ℝ
  | 0 => R₀
  | t + 1 => stockNext r (stockPath r R₀ pressure t) (pressure t)

@[simp] theorem stockNext_zero {r D : ℝ} (hD : 0 ≤ D) : stockNext r 0 D = 0 := by
  simp only [stockNext, renewal, mul_zero, zero_mul, add_zero, zero_sub]
  exact max_eq_left (neg_nonpos.mpr hD)

theorem stockNext_nonneg (r R D : ℝ) : 0 ≤ stockNext r R D := le_max_left _ _

theorem stockPath_nonneg {r R₀ : ℝ} {pressure : ℕ → ℝ} (hR₀ : 0 ≤ R₀)
    (t : ℕ) : 0 ≤ stockPath r R₀ pressure t := by
  cases t with
  | zero => exact hR₀
  | succ t => exact stockNext_nonneg _ _ _

/-- Pressure below renewal at a positive floor preserves that floor and the
normalized carrying-capacity upper bound. -/
theorem stock_bounds {r b R D : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : 0 < b) (hbr : b ≤ R) (hR : R ≤ 1) (hD : 0 ≤ D)
    (hcap : D ≤ renewal r b) : b ≤ stockNext r R D ∧ stockNext r R D ≤ 1 := by
  have hR0 : 0 ≤ R := (hb.trans_le hbr).le
  have hb1 : b ≤ 1 := hbr.trans hR
  have hfactor : 0 ≤ 1 + r - r * (R + b) := by
    nlinarith [mul_nonneg hr (show 0 ≤ 2 - R - b by linarith)]
  have hmono := mul_nonneg (sub_nonneg.mpr hbr) hfactor
  have hupper := mul_nonneg (sub_nonneg.mpr hR)
    (show 0 ≤ 1 - r * R by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hR0])
  constructor
  · apply le_trans _ (le_max_right _ _)
    dsimp [renewal] at hcap ⊢
    nlinarith
  · apply max_le (by norm_num)
    dsimp [renewal]
    nlinarith

/-- Accessible renewal never exceeds its value at the smaller of the initial
stock and the global renewal maximizer one half. -/
theorem renewal_le_capacity {r R R₀ : ℝ} (hr : 0 ≤ r)
    (hRR₀ : R ≤ R₀) : renewal r R ≤ capacity r R₀ := by
  unfold capacity
  by_cases hsmall : R₀ ≤ 1 / 2
  · rw [min_eq_left hsmall]
    have hprod := mul_nonneg hr
      (mul_nonneg (sub_nonneg.mpr hRR₀)
        (show 0 ≤ 1 - R₀ - R by linarith))
    dsimp [renewal]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hsmall)]
    have hprod := mul_nonneg hr (sq_nonneg (R - 1 / 2))
    dsimp [renewal]
    nlinarith

/-- Every pressure in the first `N` dates overshoots initial accessible
capacity by at least `ε`. The bound remains valid after absorption at zero. -/
theorem stockPath_le_of_overshoot {r R₀ ε : ℝ} {pressure : ℕ → ℝ}
    (hr : 0 ≤ r) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (N : ℕ)
    (hpressure : ∀ t < N, capacity r R₀ + ε ≤ pressure t) :
    stockPath r R₀ pressure N ≤ max 0 (R₀ - (N : ℝ) * ε) := by
  induction N with
  | zero => simp only [stockPath, Nat.cast_zero, zero_mul, sub_zero]; exact le_max_right _ _
  | succ N ih =>
    have hprevious := ih (fun t ht => hpressure t (Nat.lt_trans ht (Nat.lt_succ_self N)))
    have hstock := stockPath_nonneg (r := r) (pressure := pressure) hR₀ N
    have hNR : 0 ≤ (N : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    have hbounded : stockPath r R₀ pressure N ≤ R₀ :=
      hprevious.trans (max_le hR₀ (by linarith))
    have hrenew := renewal_le_capacity hr hbounded
    have hpress := hpressure N (Nat.lt_succ_self N)
    change max 0 (_ + renewal r _ - pressure N) ≤ _
    by_cases hremaining : 0 ≤ R₀ - (N : ℝ) * ε
    · rw [max_eq_right hremaining] at hprevious
      apply max_le_max le_rfl
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · have hzero : stockPath r R₀ pressure N = 0 := by
        rw [max_eq_left (le_of_not_ge hremaining)] at hprevious
        exact le_antisymm hprevious hstock
      rw [hzero]
      have hcap : 0 ≤ capacity r R₀ := by
        have hh : 0 ≤ min R₀ (1 / 2) := le_min hR₀ (by norm_num)
        have hh1 : min R₀ (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
        exact mul_nonneg (mul_nonneg hr hh) (sub_nonneg.mpr hh1)
      have hpress0 : 0 ≤ pressure N := by linarith
      change stockNext r 0 (pressure N) ≤ _
      rw [stockNext_zero hpress0]
      exact le_max_left _ _

/-- A finite overshoot prefix exhausts the stock once cumulative minimum loss
reaches the initial stock. -/
theorem stockPath_eq_zero_of_overshoot {r R₀ ε : ℝ} {pressure : ℕ → ℝ}
    (hr : 0 ≤ r) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (N : ℕ)
    (hpressure : ∀ t < N, capacity r R₀ + ε ≤ pressure t)
    (hdate : R₀ ≤ (N : ℝ) * ε) : stockPath r R₀ pressure N = 0 := by
  have hb := stockPath_le_of_overshoot hr hR₀ hε N hpressure
  rw [max_eq_left (sub_nonpos.mpr hdate)] at hb
  exact le_antisymm hb (stockPath_nonneg hR₀ N)

theorem finite_failure_of_overshoot {r R₀ D : ℝ} {pressure : ℕ → ℝ}
    (hr : 0 ≤ r) (hR₀ : 0 ≤ R₀) (hD : capacity r R₀ < D)
    (hpressure : ∀ t, D ≤ pressure t) : ∃ N, stockPath r R₀ pressure N = 0 := by
  have hε : 0 < D - capacity r R₀ := sub_pos.mpr hD
  obtain ⟨N, hN⟩ := exists_nat_gt (R₀ / (D - capacity r R₀))
  refine ⟨N, stockPath_eq_zero_of_overshoot hr hR₀ hε N ?_ ?_⟩
  · intro t ht
    simpa only [add_sub_cancel] using hpressure t
  · exact (div_lt_iff₀ hε).mp hN |>.le

/-- Any still viable date during a uniform-overshoot prefix is strictly below
initial stock divided by the minimum pressure overshoot. -/
theorem viable_date_lt_of_overshoot {r R₀ ε : ℝ} {pressure : ℕ → ℝ}
    (hr : 0 ≤ r) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (N : ℕ)
    (hpressure : ∀ t < N, capacity r R₀ + ε ≤ pressure t)
    (hpositive : 0 < stockPath r R₀ pressure N) : (N : ℝ) < R₀ / ε := by
  apply (lt_div_iff₀ hε).mpr
  by_contra hbad
  have hzero := stockPath_eq_zero_of_overshoot hr hR₀ hε N hpressure
    (le_of_not_gt hbad)
  exact hpositive.ne' hzero

/-- The exact constant-pressure sustainability threshold, including equality.
Sustainability here means strictly positive stock at every finite date. -/
theorem sustainable_constant_iff {r R₀ D : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1) (hD : 0 ≤ D) :
    (∀ t, 0 < stockPath r R₀ (fun _ => D) t) ↔ D ≤ capacity r R₀ := by
  constructor
  · intro hs
    by_contra hbad
    obtain ⟨N, hN⟩ := finite_failure_of_overshoot hr hR₀.le (lt_of_not_ge hbad)
      (pressure := fun _ => D) (fun _ => le_rfl)
    exact (hs N).ne' hN
  · intro hcap
    have hb : 0 < min R₀ (1 / 2) := lt_min hR₀ (by norm_num)
    have hbR : min R₀ (1 / 2) ≤ R₀ := min_le_left _ _
    have hinvariant : ∀ t, min R₀ (1 / 2) ≤ stockPath r R₀ (fun _ => D) t ∧
        stockPath r R₀ (fun _ => D) t ≤ 1 := by
      intro t
      induction t with
      | zero => exact ⟨hbR, hR₀1⟩
      | succ t ih => exact stock_bounds hr hr1 hb ih.1 ih.2 hD hcap
    exact fun t => hb.trans_le (hinvariant t).1

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
end
