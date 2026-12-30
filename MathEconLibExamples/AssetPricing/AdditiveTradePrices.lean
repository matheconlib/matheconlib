/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.AdditiveTradePrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One-asset market with proportional bid–ask costs

A net purchase of size `b-a` costs the larger of bid times size and ask times size.
The exact set of supported unit valuations is the closed bid–ask interval.
-/

@[expose] public section

open Set
namespace MathEconLib.AdditiveTradePrices

/-- Proportional net purchase cost with bid and ask slopes. -/
def bidAsk (bid ask : ℝ) (b a x : ℝ) : Prop :=
  max (bid * (b - a)) (ask * (b - a)) ≤ x

/-- Proportional bid-ask costs satisfy the transaction axioms. -/
theorem bidAsk_market (bid ask : ℝ) :
    IsIncrementBoundRelationPrice (bidAsk bid ask) where
  trans := by
    intro a b c x y hx hy
    unfold bidAsk at *
    have he : c - a = (c - b) + (b - a) := by ring
    rw [he, mul_add, mul_add]
    refine max_le ?_ ?_
    · exact add_le_add ((le_max_left _ _).trans hy) ((le_max_left _ _).trans hx)
    · exact add_le_add ((le_max_right _ _).trans hy) ((le_max_right _ _).trans hx)
  add_right := by
    intro a b x hx e
    have he : b + e - (a + e) = b - a := by ring
    simpa only [bidAsk, he] using hx
  add_right_comm := by
    intro a d e
    have he : a + d + e - (a + e + d) = 0 := by ring
    simp [bidAsk, he]
  zero_add := by
    intro a
    simp [bidAsk]
  from_zero := by
    intro a
    exact ⟨_, le_rfl⟩
  to_zero := by
    intro a
    exact ⟨_, le_rfl⟩
  bddBelow := ⟨0, fun x hx => by simpa [bidAsk] using hx⟩

/-- Exactly the prices in the closed bid-ask interval support the market. -/
theorem unitPrice_iff (bid ask p : ℝ) (hba : bid ≤ ask) :
    (∃ η ∈ additiveValues (bidAsk bid ask), η 1 = p) ↔ bid ≤ p ∧ p ≤ ask := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    have hb : bidAsk bid ask 0 1 (-bid) := by
      simpa only [bidAsk, zero_sub, mul_neg, mul_one, max_le_iff, neg_le_neg_iff] using
        And.intro (le_refl bid) hba
    have ha : bidAsk bid ask 1 0 ask := by simp [bidAsk, hba]
    have h₁ := hη.1.2 1 0 (-bid) hb
    have h₂ := hη.1.2 0 1 ask ha
    rw [hη.1.1] at h₁
    rw [hη.1.1, zero_add] at h₂
    exact ⟨by linarith, h₂⟩
  · rintro ⟨hbp, hpa⟩
    refine ⟨fun x => p * x, ⟨⟨mul_zero _, ?_⟩, fun a b => mul_add _ _ _⟩, mul_one _⟩
    intro a b x hx
    unfold bidAsk at hx
    by_cases hs : 0 ≤ b - a
    · have h : p * (b - a) ≤ ask * (b - a) := mul_le_mul_of_nonneg_right hpa hs
      have h' := h.trans ((le_max_right _ _).trans hx)
      rw [mul_sub] at h'
      linarith
    · have h : p * (b - a) ≤ bid * (b - a) :=
        mul_le_mul_of_nonpos_right hbp (le_of_not_ge hs)
      have h' := h.trans ((le_max_left _ _).trans hx)
      rw [mul_sub] at h'
      linarith

-- Exercise the general fixed-point existence theorem in a substantive market.
example (bid ask : ℝ) : (additiveValues (bidAsk bid ask)).Nonempty :=
  (bidAsk_market bid ask).additiveValues_nonempty

example (p : ℝ) :
    (∃ η ∈ additiveValues (bidAsk 3 5), η 1 = p) ↔ 3 ≤ p ∧ p ≤ 5 :=
  unitPrice_iff 3 5 p (by norm_num)

/-- Two individually executable crossed quotes, closed under composition, create a
negative-cost round trip and cannot support even a nonadditive valuation. -/
theorem crossedQuotes_noPrice (R : ℝ → ℝ → ℝ → Prop)
    (compose : ∀ {a b c x y}, R b a x → R c b y → R c a (y + x))
    (buy : R 1 0 3) (sell : R 0 1 (-4)) :
    ¬ (respectingPriceIncrementBounds R).Nonempty := by
  apply not_nonempty_of_negativeLoop (x := -1)
  · convert compose buy sell using 1; norm_num
  · norm_num

end MathEconLib.AdditiveTradePrices
