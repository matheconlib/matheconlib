/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Weighted shortfalls

These pins use only the public import. The examples check signed thresholds, ties,
and the distinction between a zero-weight observation and an entirely free problem.
-/

open MathEconLib.WeightedShortfall

namespace MathEconLibTest.Order.WeightedShortfall

section

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (w z : ι → K)

example (k : K) (hw : ∀ i, 0 ≤ w i) :
    IsGreatest (Set.range fun s : Finset ι ↦ ∑ i ∈ s, w i * (z i - k)) (loss w z k) :=
  isGreatest_loss w z k hw

example (k : K) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) :
    ∑ i ∈ s, w i * (z i - k) = loss w z k ↔
      (∀ i, 0 < w i → k < z i → i ∈ s) ∧ (∀ i ∈ s, 0 < w i → k ≤ z i) :=
  sum_eq_loss_iff w z k hw s

example (B k : K) (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) :
    (loss w z k ≤ B ↔ ∀ s : Finset ι, 0 < ∑ i ∈ s, w i → bound w z B s ≤ k) :=
  loss_le_iff w z B k hw hB

example (B : K) (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hpos : 0 < ∑ i, w i) :
    ∃ s : Finset ι, (0 < ∑ i ∈ s, w i) ∧ loss w z (bound w z B s) = B ∧
      ∀ k, loss w z k ≤ B ↔ bound w z B s ≤ k :=
  exists_threshold w z B hw hB hpos

example (B : K) (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) (hpos : 0 < ∑ i, w i) :
    (0 < ∑ i ∈ active w z B, w i) ∧ loss w z (bound w z B (active w z B)) = B ∧
      (∀ k, loss w z k ≤ B ↔ bound w z B (active w z B) ≤ k) ∧
      (∀ i, i ∈ active w z B ↔ bound w z B (active w z B) ≤ z i) :=
  active_spec w z B hw hB hpos

end

/-! ## Boundary cases -/

-- A large allowance puts the threshold strictly below zero.
example (k : ℚ) :
    loss (fun _ : Unit ↦ 1) (fun _ ↦ 1) k ≤ 5 / 2 ↔ -3 / 2 ≤ k := by
  rw [loss, Fintype.sum_unique, one_mul, max_le_iff,
    and_iff_left (by decide +kernel : (0 : ℚ) ≤ 5 / 2), sub_le_comm,
    show (1 : ℚ) - 5 / 2 = -3 / 2 by decide +kernel]

-- A strict tail would lose both tied observations at zero allowance.
example (x : ℝ) : active (fun _ : Bool ↦ 1) (fun _ ↦ x) 0 = Finset.univ := by
  ext i
  simp [active, loss]

-- Only the positive-weight observation constrains the level.
example (x y k : ℝ) :
    loss (fun i : Bool ↦ if i then 1 else 0) (fun i ↦ if i then x else y) k ≤ 0 ↔ x ≤ k := by
  simp [loss, max_le_iff]

example (w z : Empty → ℚ) (k : ℚ) : loss w z k = 0 := by
  simp [loss]

example {ι : Type*} [Fintype ι] (z : ι → ℝ) (k : ℝ) : loss (fun _ ↦ 0) z k ≤ 0 := by
  rw [loss_le_iff _ _ _ _ (fun _ ↦ le_rfl) le_rfl]
  simp

end MathEconLibTest.Order.WeightedShortfall
