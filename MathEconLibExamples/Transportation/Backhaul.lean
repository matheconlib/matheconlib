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
# Pooling empty returns between two terminals

Each load uses one truck leg. One load in each direction can share a round trip.
All such pairings are available, and the cost of the loaded legs is fixed.
After optimizing each fleet separately, the carriers can pool dispatch for a flat fee.
The decision concerns joint cost and leaves transfers between carriers unspecified.

For two-terminal backhauling with geographic costs, see
[Truck backhauling on two terminal networks](https://doi.org/10.1016/0191-2615(85)90014-1).
-/

@[expose] public section

namespace MathEconLibExamples.Backhaul

open MathEconLib MathEconLib.Preferences

/-- Empty legs when p opposing loads are paired, for p at most the smaller load count. -/
def emptyLegs (a b p : ℕ) : ℕ := (a - p) + (b - p)

/-- Residual empty legs from directional imbalance. -/
def minimumEmpty (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- The smaller directional count is the unique number of pairs minimizing empty legs. -/
theorem optimal_pairing {a b p : ℕ} (hp : p ≤ min a b) :
    minimumEmpty a b ≤ emptyLegs a b p ∧
    (emptyLegs a b p = minimumEmpty a b ↔ p = min a b) := by
  unfold emptyLegs minimumEmpty
  omega

/-- New pairs that can be made from the two fleets' unmatched loads. -/
def newPairs (a b c d : ℕ) : ℕ := min (a - b) (d - c) + min (b - a) (c - d)

/-- Every new pair eliminates two empty legs. A sum identity avoids truncated savings. -/
theorem pooling_identity (a b c d : ℕ) :
    minimumEmpty a b + minimumEmpty c d =
      minimumEmpty (a + c) (b + d) + 2 * newPairs a b c d := by
  unfold minimumEmpty newPairs
  omega

/-- Pooling reduces empty travel exactly when the two imbalances point opposite ways. -/
theorem fewer_empty_iff (a b c d : ℕ) :
    minimumEmpty (a + c) (b + d) < minimumEmpty a b + minimumEmpty c d ↔
      (b < a ∧ c < d) ∨ (a < b ∧ d < c) := by
  rw [pooling_identity]
  unfold newPairs
  omega

/-- Joint empty-leg expenditure, including the coordination fee only if pooling. -/
def cost (a b c d : ℕ) (price fee : ℝ) (pool : Bool) : ℝ :=
  if pool then price * minimumEmpty (a + c) (b + d) + fee
  else price * (minimumEmpty a b + minimumEmpty c d : ℕ)

/-- A fee equal to the avoided empty-leg expenditure makes pooling weakly optimal.
The comparison is algebraic and also covers zero prices and subsidies. -/
theorem pooling_optimal_iff (a b c d : ℕ) (price fee : ℝ) :
    true ∈ Choice.maximizers
      (Preference.ofUtility (fun pool ↦ -cost a b c d price fee pool)) Set.univ ↔
      fee ≤ price * (2 * newPairs a b c d : ℕ) := by
  have h : cost a b c d price fee true ≤ cost a b c d price fee false ↔
      fee ≤ price * (2 * newPairs a b c d : ℕ) := by
    simp only [cost, Bool.false_eq_true, ite_false, ite_true, pooling_identity, Nat.cast_add,
      mul_add, add_le_add_iff_left]
  rw [Choice.mem_maximizers_ofUtility, ← h]
  constructor
  · intro hx
    exact neg_le_neg_iff.mp (hx.2 (Set.mem_univ false))
  · intro hx
    refine ⟨Set.mem_univ _, fun p _ ↦ ?_⟩
    cases p
    · exact neg_le_neg hx
    · exact le_rfl

/-- Three new pairs save six empty legs at five each. Both choices are optimal at thirty. -/
theorem fee_tie (p : Bool) :
    p ∈ Choice.maximizers
      (Preference.ofUtility (fun q ↦ -cost 8 3 2 5 5 30 q)) Set.univ := by
  refine (Choice.mem_maximizers_ofUtility _).2 ⟨Set.mem_univ _, fun q _ ↦ ?_⟩
  cases p <;> cases q <;> norm_num [cost, minimumEmpty]

end MathEconLibExamples.Backhaul
