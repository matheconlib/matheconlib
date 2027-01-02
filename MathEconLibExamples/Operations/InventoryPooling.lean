/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-!
# When does inventory pooling strictly reduce expected shortages?

Sites stock a homogeneous good before demand is observed. In each joint state,
x i is demand less stock at site i. Compare isolated sites with costless,
unlimited transfers after observing the state. The distribution may correlate
demands arbitrarily. Stocks are fixed. We also study a shared hub with bounded throughput.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.InventoryPooling

open MathEconLib.Probability Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- Unmet demand if no transfers are possible. -/
def isolated (x : I → ℝ) : ℝ := ∑ i, max (x i) 0

/-- Unmet demand when all sites share a single stock. -/
def pooled (x : I → ℝ) : ℝ := max (∑ i, x i) 0

/-- Transfers match the short side of the market, state by state. -/
theorem saved (x : I → ℝ) :
    isolated x - pooled x = min (isolated x) (isolated (-x)) := by
  have h : (∑ i, x i) = isolated x - isolated (-x) := by
    unfold isolated
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply]
    rcases le_total (x i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  unfold pooled
  rw [h]
  rcases le_total (isolated x) (isolated (-x)) with hl | hl
  · rw [max_eq_right (sub_nonpos.mpr hl), sub_zero, min_eq_left hl]
  · rw [max_eq_left (sub_nonneg.mpr hl), min_eq_right hl, sub_sub_cancel]

private theorem shortage_pos (x : I → ℝ) : 0 < isolated x ↔ ∃ i, 0 < x i := by
  unfold isolated
  rw [sum_pos_iff_of_nonneg (fun i _ ↦ le_max_right _ _)]
  simp

/-- The exact maximum break-even fee for a risk-neutral operator with unit
shortage penalty is the expected volume of matched transfers. -/
theorem breakEven (d : FinDist Ω) (x : Ω → I → ℝ) (fee : ℝ) :
    d.expect (fun s ↦ pooled (x s)) + fee ≤ d.expect (fun s ↦ isolated (x s)) ↔
      fee ≤ d.expect (fun s ↦ min (isolated (x s)) (isolated (-(x s)))) := by
  simp only [← saved, FinDist.expect_sub]
  constructor <;> intro h <;> linarith

/-- A shortage and a surplus must coexist in one positive-probability state.
Separate marginal evidence of shortages and surpluses is insufficient. -/
theorem strict_iff (d : FinDist Ω) (x : Ω → I → ℝ) :
    d.expect (fun s ↦ pooled (x s)) < d.expect (fun s ↦ isolated (x s)) ↔
      ∃ s, 0 < d.pmf s ∧ (∃ i, 0 < x s i) ∧ (∃ j, x s j < 0) := by
  have hn (y : I → ℝ) : 0 ≤ isolated y := sum_nonneg fun _ _ ↦ le_max_right _ _
  rw [← sub_pos, ← FinDist.expect_sub, FinDist.expect_eq_sum]
  simp only [smul_eq_mul, saved]
  rw [sum_pos_iff_of_nonneg (fun s _ ↦ mul_nonneg (d.nonneg s) (le_min (hn _) (hn _)))]
  simp only [mem_univ, true_and, mul_pos_iff, not_lt_of_ge (d.nonneg _), false_and, or_false,
    lt_min_iff, shortage_pos, Pi.neg_apply, neg_pos]

/-- A shared hub can match at most its throughput and the available imbalance. -/
def volume (x : I → ℝ) (K : ℝ) : ℝ := min K (isolated x - pooled x)

/-- Proportional rationing realizes any nonnegative target up to total claims,
including the case in which total claims vanish. -/
private theorem ration (y : I → ℝ) (q : ℝ) (hq : 0 ≤ q) (hy : q ≤ isolated y) :
    ∃ f : I → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ max (y i) 0) ∧ ∑ i, f i = q := by
  rcases hq.eq_or_lt with h | h
  · exact ⟨fun _ ↦ 0, fun i ↦ ⟨le_rfl, le_max_right _ _⟩, by simp [← h]⟩
  have hp := h.trans_le hy
  refine ⟨fun i ↦ q / isolated y * max (y i) 0, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact mul_nonneg (div_nonneg hq hp.le) (le_max_right _ _)
  · exact mul_le_of_le_one_left (le_max_right _ _) ((div_le_one hp).mpr hy)
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ hp.ne'

/-- The feasible throughputs of a lossless hub form a closed interval.
Each site receives at most its shortage and sends at most its surplus. -/
theorem feasible_iff (x : I → ℝ) (K q : ℝ) :
    (q ≤ K ∧ ∃ receive send : I → ℝ,
      (∀ i, 0 ≤ receive i ∧ receive i ≤ max (x i) 0) ∧
      (∀ i, 0 ≤ send i ∧ send i ≤ max (-x i) 0) ∧
      (∑ i, receive i) = q ∧ (∑ i, send i) = q) ↔ 0 ≤ q ∧ q ≤ volume x K := by
  rw [volume, saved, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨hk, r, s, hr, hs, hrq, hsq⟩
    exact ⟨hrq ▸ sum_nonneg (fun i _ ↦ (hr i).1), hk,
      hrq ▸ sum_le_sum (fun i _ ↦ (hr i).2), hsq ▸ sum_le_sum (fun i _ ↦ (hs i).2)⟩
  · rintro ⟨hq, hk, hr, hs⟩
    obtain ⟨r, hr', hrq⟩ := ration x q hq hr
    obtain ⟨s, hs', hsq⟩ := ration (-x) q hq hs
    exact ⟨hk, r, s, hr', hs', hrq, hsq⟩

/-- An expansion is strictly valuable exactly when the old hub is a bottleneck
in a positive-probability state. No independence of demand is needed. -/
theorem expansion_iff (d : FinDist Ω) (x : Ω → I → ℝ) {K L : ℝ} (h : K < L) :
    d.expect (fun s ↦ volume (x s) K) < d.expect (fun s ↦ volume (x s) L) ↔
      ∃ s, 0 < d.pmf s ∧ K < isolated (x s) ∧ K < isolated (-(x s)) := by
  have hn (s : Ω) : 0 ≤ volume (x s) L - volume (x s) K :=
    sub_nonneg.mpr (min_le_min_right _ h.le)
  have gain (s : Ω) : 0 < volume (x s) L - volume (x s) K ↔
      K < isolated (x s) ∧ K < isolated (-(x s)) := by
    rw [sub_pos, volume, volume, saved, ← lt_min_iff]
    rcases lt_or_ge K (min (isolated (x s)) (isolated (-(x s)))) with ht | ht
    · rw [min_eq_left ht.le]
      exact iff_of_true (lt_min h ht) ht
    · rw [min_eq_right ht, min_eq_right (ht.trans h.le)]
      exact iff_of_false (lt_irrefl _) (not_lt.mpr ht)
  rw [← sub_pos, ← FinDist.expect_sub, FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [sum_pos_iff_of_nonneg (fun s _ ↦ mul_nonneg (d.nonneg s) (hn s))]
  simp only [mem_univ, true_and, mul_pos_iff, not_lt_of_ge (d.nonneg _), false_and,
    or_false, gain]

end MathEconLibExamples.InventoryPooling
