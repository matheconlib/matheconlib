/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Expansion costs with yield losses

Stages are listed from final processing back toward raw supply. Each stage
can buy additional input capacity at a constant unit price. Output is its
retained fraction of input. There are no by-product credits or fixed costs.
-/

@[expose] public section

namespace MathEconLibExamples.YieldChain

/-- A stage with input capacity, expansion price and positive retained fraction. -/
structure Stage where
  capacity : ℝ
  price : ℝ
  retention : ℝ
  capacity_nonneg : 0 ≤ capacity
  price_nonneg : 0 ≤ price
  positive : 0 < retention
  at_most_one : retention ≤ 1

/-- Feasibility allows excess production, unused additions and leftover budget. -/
def delivers : List Stage → ℝ → ℝ → Prop
  | [], _, B => 0 ≤ B
  | s :: rest, q, B => ∃ input extra : ℝ, 0 ≤ input ∧ 0 ≤ extra ∧
      input ≤ s.capacity + extra ∧ q ≤ s.retention * input ∧
      delivers rest input (B - s.price * extra)

/-- Work backward from saleable output and buy just the input shortfalls. -/
noncomputable def minimum : List Stage → ℝ → ℝ
  | [], _ => 0
  | s :: rest, q => s.price * max 0 (q / s.retention - s.capacity) +
      minimum rest (q / s.retention)

/-- Larger orders cannot cost less. -/
theorem monotone_minimum (chain : List Stage) : Monotone (minimum chain) := by
  induction chain with
  | nil => exact fun _ _ _ ↦ le_rfl
  | cons s rest ih =>
    intro x y h
    have ht := div_le_div_of_nonneg_right h s.positive.le
    simp only [minimum]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub ht le_rfl)) s.price_nonneg) (ih ht)

/-- Exact budget threshold, attained by running each stage at the required input. -/
theorem delivers_iff (chain : List Stage) {q B : ℝ} (hq : 0 ≤ q) :
    delivers chain q B ↔ minimum chain q ≤ B := by
  induction chain generalizing q B with
  | nil => simp [delivers, minimum]
  | cons s rest ih =>
    rw [delivers, minimum]
    constructor
    · rintro ⟨x, a, hx, ha, hc, hy, h⟩
      have ht := (div_le_iff₀ s.positive).mpr (by rwa [mul_comm] : q ≤ x * s.retention)
      have he : max 0 (q / s.retention - s.capacity) ≤ a := max_le ha (by linarith)
      have hu := (monotone_minimum rest ht).trans ((ih hx).mp h)
      linarith [mul_le_mul_of_nonneg_left he s.price_nonneg]
    · intro h
      have hx := div_nonneg hq s.positive.le
      refine ⟨q / s.retention, max 0 (q / s.retention - s.capacity), hx,
        le_max_left _ _, ?_, ?_, (ih hx).mpr (by linarith)⟩
      · linarith [le_max_right (0 : ℝ) (q / s.retention - s.capacity)]
      · rw [mul_div_cancel₀ _ s.positive.ne']

/-- Raising one stage's retention weakly reduces costs throughout its upstream chain. -/
theorem better_yield (s t : Stage) (rest : List Stage) {q : ℝ} (hq : 0 ≤ q)
    (hc : s.capacity = t.capacity) (hp : s.price = t.price) (hy : s.retention ≤ t.retention) :
    minimum (t :: rest) q ≤ minimum (s :: rest) q := by
  have ht := div_le_div_of_nonneg_left hq s.positive hy
  rw [minimum, minimum, hc, hp]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_sub ht le_rfl)) t.price_nonneg) (monotone_minimum rest ht)

/-- With a positive price and an original shortfall, strict improvement pays strictly. -/
theorem strict_saving (s t : Stage) (rest : List Stage) {q : ℝ} (hq : 0 < q)
    (hc : s.capacity = t.capacity) (hp : s.price = t.price) (hprice : 0 < s.price)
    (hy : s.retention < t.retention) (h : s.capacity < q / s.retention) :
    minimum (t :: rest) q < minimum (s :: rest) q := by
  have ht := div_lt_div_of_pos_left hq s.positive hy
  rw [minimum, minimum, ← hc, ← hp, max_eq_right (sub_nonneg.mpr h.le)]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left
    (max_lt (sub_pos.mpr h) (by linarith)) hprice) (monotone_minimum rest ht.le)

/-- Raw input when every stage meets its downstream order exactly. -/
noncomputable def raw : List Stage → ℝ → ℝ
  | [], q => q
  | s :: rest, q => raw rest (q / s.retention)

/-- Losses compound multiplicatively across stages. -/
theorem raw_eq (chain : List Stage) (q : ℝ) :
    raw chain q = q / (chain.map Stage.retention).prod := by
  induction chain generalizing q with
  | nil => simp [raw]
  | cons s rest ih => simp [raw, ih, div_div]

/-- Two stages retaining 80% and 50% need ten inputs for four outputs. -/
example :
    let last : Stage := ⟨7, 3, 0.5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let first : Stage := ⟨8, 2, 0.8, by norm_num, by norm_num, by norm_num, by norm_num⟩
    raw [last, first] 4 = 10 ∧ minimum [last, first] 4 = 7 := by
  norm_num [raw, minimum, max_def]

end MathEconLibExamples.YieldChain
