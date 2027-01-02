/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Choosing a fertilizer rate in equal increments

A grower knows gross crop revenue per acre at each available rate. The price is per
increment per acre. The two neighboring returns give the entire price interval
supporting a rate, including ties. A separate fee for making a pass requires comparing
the best positive rate with skipping the pass.

Motivation: University of Minnesota Extension, "With high nitrogen fertilizer prices and
low corn prices, can you decrease your nitrogen rate for 2026?"
https://blog-crop-news.extension.umn.edu/2025/10/with-high-nitrogen-fertilizer-prices.html
The discrete model and numbers are illustrative. No field response is estimated here.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Fertilizer

open Preferences

/-- Net revenue before any fixed application fee. -/
def net (R : ℕ → ℝ) (p : ℝ) (k : ℕ) : ℝ := R k - p * k

/-- Marginal gross revenue weakly falls over the available increments. -/
def Diminishing (R : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < N → R (j + 1) - R j ≤ R (i + 1) - R i

private theorem along {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i ≤ f (i + 1)) : f a ≤ f b := by
  suffices ∀ j, a ≤ j → j ≤ b → f a ≤ f j from this b hab le_rfl
  intro j
  induction j with
  | zero =>
    intro ha _
    rw [show a = 0 by omega]
  | succ j ih =>
    intro ha hj
    rcases ha.eq_or_lt with he | hl
    · rw [he]
    exact (ih (by omega) (by omega)).trans (h j (by omega) (by omega))

private theorem step (R : ℕ → ℝ) (p : ℝ) (i : ℕ) :
    net R p (i + 1) - net R p i = R (i + 1) - R i - p := by
  simp only [net, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  linarith

/-- Two adjacent comparisons certify a global choice. Use lower bound zero when
skipping is allowed, or one to optimize conditional on making a pass. -/
theorem optimal_iff {R : ℕ → ℝ} {N : ℕ} (hR : Diminishing R N) (p : ℝ) (L k : ℕ) :
    k ∈ Choice.maximizers (Preference.ofUtility (net R p)) (Set.Icc L N) ↔
      k ∈ Set.Icc L N ∧ (L < k → p ≤ R k - R (k - 1)) ∧
        (k < N → R (k + 1) - R k ≤ p) := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  refine and_congr_right fun hk => ?_
  obtain ⟨hL, hN⟩ := hk
  constructor
  · intro hm
    constructor
    · intro hl
      have ht := step R p (k - 1)
      rw [show k - 1 + 1 = k by omega] at ht
      linarith only [ht, hm (k - 1) ⟨by omega, by omega⟩]
    · intro hu
      linarith only [step R p k, hm (k + 1) ⟨by omega, hu⟩]
  · rintro ⟨left, right⟩ j ⟨hj, hj'⟩
    rcases le_total j k with h | h
    · refine along (f := net R p) h fun i hi hi' => ?_
      have hd := hR i (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hd
      linarith only [hd, left (by omega), step R p i]
    · have ht : -net R p k ≤ -net R p j := by
        refine along (f := fun i => -net R p i) h fun i hi hi' => ?_
        linarith only [hR k i hi (by omega), right (by omega), step R p i]
      exact neg_le_neg_iff.mp ht

/-- A strict price increase orders every pair of optimal rates, even for a noisy
revenue table without diminishing returns. -/
theorem rate_le_of_price_lt {R : ℕ → ℝ} {p q : ℝ} {S : Set ℕ} {a b : ℕ} (hp : p < q)
    (ha : a ∈ Choice.maximizers (Preference.ofUtility (net R p)) S)
    (hb : b ∈ Choice.maximizers (Preference.ofUtility (net R q)) S) : b ≤ a := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff] at ha hb
  apply le_of_not_gt
  intro h
  have ht : (a : ℝ) < b := Nat.cast_lt.mpr h
  have h₁ := ha.2 b hb.1
  have h₂ := hb.2 a ha.1
  unfold net at h₁ h₂
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hp) (sub_pos.mpr ht)]

/-- The contractor charges once if any fertilizer is applied. -/
def afterFee (R : ℕ → ℝ) (p fee : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then R 0 else net R p k - fee

/-- A best positive rate remains optimal exactly up to this application fee. -/
theorem fee_iff {R : ℕ → ℝ} {N k : ℕ} {p : ℝ} (fee : ℝ)
    (hk : k ∈ Choice.maximizers (Preference.ofUtility (net R p)) (Set.Icc 1 N)) :
    k ∈ Choice.maximizers (Preference.ofUtility (afterFee R p fee)) (Set.Icc 0 N) ↔
      fee ≤ net R p k - R 0 := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff] at hk ⊢
  have hpos : k ≠ 0 := Nat.ne_of_gt hk.1.1
  constructor
  · intro h
    have ht := h.2 0 ⟨le_rfl, Nat.zero_le _⟩
    simp [afterFee, hpos] at ht
    linarith
  · intro h
    refine ⟨⟨Nat.zero_le _, hk.1.2⟩, fun j hj => ?_⟩
    rw [afterFee, afterFee, ite_eq_right hpos]
    split
    · linarith
    · rename_i hj0
      have ht := hk.2 j ⟨Nat.pos_of_ne_zero hj0, hj.2⟩
      linarith only [ht]

/-- A synthetic table with successive returns of twelve, eight and four dollars. -/
def revenue (k : ℕ) : ℝ := 14 * (k : ℝ) - 2 * (k : ℝ) ^ 2

/-- At eight dollars per increment the first two positive rates tie. Charging five
dollars for a pass makes both unprofitable relative to skipping. -/
theorem tied_rates :
    (∀ k ∈ Set.Icc (0 : ℕ) 3, net revenue 8 k ≤ net revenue 8 1) ∧
    net revenue 8 1 = net revenue 8 2 ∧ afterFee revenue 8 5 2 < afterFee revenue 8 5 0 := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hu := hk.2
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with h | h | h | h <;>
      rw [h] <;> norm_num [net, revenue]
  · norm_num [afterFee, net, revenue]

/-- A fixed fee can make the first increment lose money while two together pay. -/
theorem first_step_fails :
    afterFee revenue 4 10 1 < afterFee revenue 4 10 0 ∧
      afterFee revenue 4 10 0 < afterFee revenue 4 10 2 := by
  norm_num [afterFee, net, revenue]

end MathEconLib.Examples.Fertilizer
