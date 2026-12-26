/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Complementary capital in a two-stage process

The separator makes x units available and the return line handles k units.
In the application both capacities are nonnegative. The plant can idle.
Arbitrary separate equipment charges cancel from the cross difference.
The increasing differences argument uses the cardinal interface of Topkis.
-/

@[expose] public section

namespace MathEconLibExamples.CapitalOverlap

open MathEconLib.ComparativeStatics MathEconLib.Preferences

/-- Net value with unit return margin m and separate capital costs. -/
noncomputable def net (m : ℝ) (a b : ℝ → ℝ) (x k : ℝ) : ℝ :=
  max 0 m * min x k - a x - b k

variable {x y k l : ℝ}

/-- The interaction is exactly the margin on the common part of the increments. -/
theorem cross_difference (m : ℝ) (a b : ℝ → ℝ) (hx : x ≤ y) (hk : k ≤ l) :
    net m a b y l + net m a b x k - (net m a b y k + net m a b x l) =
      max 0 m * max 0 (min y l - max x k) := by
  have h : min y l + min x k - (min y k + min x l) = max 0 (min y l - max x k) := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [← h]
  unfold net
  ring

/-- Increasing differences hold even for nonconvex separate charges. -/
theorem increasing_differences (m : ℝ) (a b : ℝ → ℝ) (hx : x ≤ y) (hk : k ≤ l) :
    net m a b y k + net m a b x l ≤ net m a b y l + net m a b x k := by
  rw [← sub_nonneg, cross_difference m a b hx hk]
  exact mul_nonneg (le_max_left _ _) (le_max_left _ _)

/-- Strict complementarity requires positive margin and positive overlap length. -/
theorem strict_iff (m : ℝ) (a b : ℝ → ℝ) (hx : x ≤ y) (hk : k ≤ l) :
    net m a b y k + net m a b x l < net m a b y l + net m a b x k ↔
      0 < m ∧ max x k < min y l := by
  rw [← sub_pos, cross_difference m a b hx hk]
  constructor
  · intro h
    have h₁ := pos_of_mul_pos_left h (le_max_left _ _)
    have h₂ := pos_of_mul_pos_right h (le_max_left _ _)
    exact ⟨(lt_max_iff.mp h₁).resolve_left (lt_irrefl _),
      sub_pos.mp ((lt_max_iff.mp h₂).resolve_left (lt_irrefl _))⟩
  · rintro ⟨hm, ho⟩
    exact mul_pos (hm.trans_le (le_max_right _ _)) ((sub_pos.mpr ho).trans_le (le_max_right _ _))

/-- Higher return capacity preserves a preference for a larger separator. -/
theorem single_crossing (m : ℝ) (a b : ℝ → ℝ) :
    SingleCrossing fun k ↦ Preference.ofUtility (net m a b · k) :=
  singleCrossing_ofUtility_of_increasingDifferences (f := net m a b)
    fun _ _ _ _ hx hk ↦ increasing_differences m a b hx hk

/-- Touching intervals have no extra joint value, even at positive margin. -/
example (a b : ℝ → ℝ) :
    net 6 a b 3 5 + net 6 a b 2 3 - (net 6 a b 3 3 + net 6 a b 2 5) = 0 := by
  rw [cross_difference 6 a b (by norm_num) (by norm_num)]
  norm_num [min_def, max_def]

end MathEconLibExamples.CapitalOverlap
