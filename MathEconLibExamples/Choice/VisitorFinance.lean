/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Financing water service and conservation with visitor fees

A destination reserves water for residents before selling divisible visitor permits.
Water capacity and the reserve are measured in visitor equivalents. Habitat protection
also caps visits. At volume q the market-clearing fee net of variable service cost is
a - q (linear demand in normalized units). Fixed upkeep and conservation spending
must be covered from this margin and a grant within one period.

The objective is fiscal capacity. The model takes demand and ecological limits as given
and makes no welfare or causal claim about tourism.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.VisitorFinance

open MathEconLib.Choice MathEconLib.Preferences

/-- Feasible visits after protecting resident service and habitat. -/
def visits (water reserve habitat : ℝ) : Set ℝ :=
  {q | 0 ≤ q ∧ reserve + q ≤ water ∧ q ≤ habitat}

/-- Fee income net of variable costs, before either fixed commitment. -/
def receipts (a q : ℝ) : ℝ := q * (a - q)

/-- Visit volume at the tighter of the two physical limits and the revenue peak. -/
def target (a water reserve habitat : ℝ) : ℝ :=
  min (water - reserve) (min habitat (a / 2))

variable {a w r h q : ℝ}

/-- A destination with enough water for residents can implement the target. -/
theorem target_mem (ha : 0 ≤ a) (hw : r ≤ w) (hh : 0 ≤ h) :
    target a w r h ∈ visits w r h := by
  unfold target
  exact ⟨le_min (sub_nonneg.mpr hw) (le_min hh (by linarith)),
    by linarith [min_le_left (w - r) (min h (a / 2))],
    (min_le_right _ _).trans (min_le_left _ _)⟩

/-- Exact loss from a competing policy, including the scarcity term at a binding cap. -/
theorem receipts_gap (a x q : ℝ) :
    receipts a x - receipts a q = (x - q) ^ 2 + (a - 2 * x) * (x - q) := by
  unfold receipts
  ring

/-- The scarcity term is nonnegative for every feasible alternative. -/
theorem sq_le_loss (a : ℝ) (hq : q ∈ visits w r h) :
    (target a w r h - q) ^ 2 ≤ receipts a (target a w r h) - receipts a q := by
  rw [receipts_gap]
  apply le_add_of_nonneg_right
  by_cases he : target a w r h = a / 2
  · rw [he, show a - 2 * (a / 2) = 0 by ring, zero_mul]
  have hu : target a w r h ≤ a / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hq' : q ≤ target a w r h := by
    obtain ⟨_, hw, hh⟩ := hq
    refine le_min (by linarith) (le_min hh ?_)
    by_contra! ht
    exact he (le_antisymm hu (le_min (by linarith) (le_min (by linarith) le_rfl)))
  exact mul_nonneg (by linarith) (sub_nonneg.mpr hq')

/-- Exactly one feasible volume maximizes available funding. -/
theorem mem_maximizers_iff (ha : 0 ≤ a) (hw : r ≤ w) (hh : 0 ≤ h) :
    q ∈ maximizers (Preference.ofUtility (receipts a)) (visits w r h) ↔
      q = target a w r h := by
  rw [mem_maximizers_ofUtility]
  have ht := target_mem ha hw hh
  constructor
  · rintro ⟨hq, hm⟩
    have hc : receipts a (target a w r h) ≤ receipts a q := hm ht
    by_contra hn
    linarith [sq_le_loss a hq, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))]
  · rintro rfl
    exact ⟨ht, fun x hx ↦ sub_nonneg.mp ((sq_nonneg _).trans (sq_le_loss a hx))⟩

/-- Least nonnegative outside funding for the two commitments. -/
def minimumGrant (a w r h upkeep protection : ℝ) : ℝ :=
  max 0 (upkeep + protection - receipts a (target a w r h))

/-- A nonnegative grant suffices exactly at or above the stated threshold.
The witness respects both limits, even at equality. -/
theorem funded_iff (ha : 0 ≤ a) (hw : r ≤ w) (hh : 0 ≤ h)
    (upkeep protection grant : ℝ) :
    (0 ≤ grant ∧ ∃ x ∈ visits w r h, upkeep + protection ≤ receipts a x + grant) ↔
      minimumGrant a w r h upkeep protection ≤ grant := by
  unfold minimumGrant
  rw [max_le_iff]
  constructor
  · rintro ⟨hg, x, hx, hf⟩
    exact ⟨hg, by linarith [sq_le_loss a hx, sq_nonneg (target a w r h - x)]⟩
  · rintro ⟨hg, hf⟩
    exact ⟨hg, _, target_mem ha hw hh, by linarith⟩

/-- Extra treatment capacity raises maximum receipts precisely when the old
water limit was strictly below both the habitat limit and the revenue peak. -/
theorem expansion_iff (ha : 0 ≤ a) (hw : r ≤ w) (hh : 0 ≤ h)
    {v : ℝ} (hv : w < v) :
    receipts a (target a w r h) < receipts a (target a v r h) ↔
      w - r < h ∧ w - r < a / 2 := by
  rw [← lt_min_iff]
  constructor
  · intro hf
    by_contra! hn
    unfold target at hf
    rw [min_eq_right hn, min_eq_right (show min h (a / 2) ≤ v - r by linarith)] at hf
    exact lt_irrefl _ hf
  · intro hl
    have ht : target a w r h < target a v r h := by
      unfold target
      rw [min_eq_left hl.le]
      exact lt_min (by linarith) hl
    obtain ⟨hx, hy, hz⟩ := target_mem ha hw hh
    have hm : target a w r h ∈ visits v r h := ⟨hx, hy.trans hv.le, hz⟩
    exact sub_pos.mp ((sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne')).trans_le (sq_le_loss a hm))

/- Illustrative budget. With four units reserved, capacity six supports two visits
and earns sixteen. A third visit raises receipts to twenty-one. The habitat cap
then binds, even if the treatment plant doubles in size. -/
example : minimumGrant 10 6 4 3 12 9 = 5 ∧ minimumGrant 10 7 4 3 12 9 = 0 ∧
    receipts 10 (target 10 14 4 3) = 21 := by
  norm_num [minimumGrant, receipts, target, min_def, max_def]

end MathEconLibExamples.VisitorFinance
