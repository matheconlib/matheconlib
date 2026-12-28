/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Netting signed requirements

For a finite family of signed requirements, lossless unrestricted sharing matches the smaller
of total positive and total negative parts. The identities use Mathlib's positive and negative
parts, and impose no common-price, probability or engineering assumptions.

This shares the accounting in the aquaculture and inventory pooling examples, as suggested
by @kajitetsuya in the review of MEL PR #1433.
-/

@[expose] public section

namespace MathEconLib.Netting

open Finset

variable {ι : Type*}

private theorem sum_parts_sub (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, (a i)⁺) - (∑ i ∈ s, (a i)⁻) = ∑ i ∈ s, a i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ posPart_sub_negPart (a i)

/-- Matched deficits and surpluses equal the reduction in positive requirements. -/
theorem matched_eq_saved (s : Finset ι) (a : ι → ℝ) :
    min (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) =
      (∑ i ∈ s, (a i)⁺) - (∑ i ∈ s, a i)⁺ := by
  rw [← sum_parts_sub s a, posPart_def]
  change min (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) =
    (∑ i ∈ s, (a i)⁺) - max ((∑ i ∈ s, (a i)⁺) - (∑ i ∈ s, (a i)⁻)) 0
  rcases le_total (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) with hle | hle
  · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
  · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle, sub_sub_cancel]

/-- Twice the matched amount equals the reduction in absolute imbalance. -/
theorem two_mul_matched_eq_abs (s : Finset ι) (a : ι → ℝ) :
    2 * min (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) =
      (∑ i ∈ s, |a i|) - |∑ i ∈ s, a i| := by
  have ha : (∑ i ∈ s, (a i)⁺) + (∑ i ∈ s, (a i)⁻) = ∑ i ∈ s, |a i| := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ posPart_add_negPart (a i)
  rw [← sum_parts_sub s a, ← ha]
  rcases le_total (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

/-- Strict savings require opposite signed requirements within the same family. -/
theorem matched_pos_iff (s : Finset ι) (a : ι → ℝ) :
    0 < min (∑ i ∈ s, (a i)⁺) (∑ i ∈ s, (a i)⁻) ↔
      (∃ i ∈ s, 0 < a i) ∧ ∃ j ∈ s, a j < 0 := by
  rw [lt_min_iff,
    sum_pos_iff_of_nonneg (fun i _ ↦ posPart_nonneg (a i)),
    sum_pos_iff_of_nonneg (fun i _ ↦ negPart_nonneg (a i))]
  simp only [posPart_pos_iff, negPart_pos_iff]

end MathEconLib.Netting
