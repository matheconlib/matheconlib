/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLibExamples.Choice.SerialExpansion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Least-cost expansion of a series production chain

Each unit of output passes through every stage. Capacity additions are divisible,
unbounded and independently priced. The intended targets and installed capacities
are nonnegative. No fixed costs, bypasses or yield losses are modeled.
-/

@[expose] public section

namespace MathEconLibExamples.ChainExpansion

open MathEconLib MathEconLib.Preferences
open MathEconLib.Examples.Choice.SerialExpansion (shortfall)

variable {I : Type*}

/-- Every stage must support the same throughput. -/
def feasible (c : I → ℝ) (q : ℝ) : Set (I → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ q ≤ c i + x i}

/-- The stagewise shortfall. -/
noncomputable def required (c : I → ℝ) (q : ℝ) (i : I) : ℝ :=
  shortfall c q i

/-- Total investment in additional capacity. -/
noncomputable def cost [Fintype I] (p x : I → ℝ) : ℝ := ∑ i, p i * x i

variable {c p x : I → ℝ} {q : ℝ}

theorem feasible_iff : x ∈ feasible c q ↔ ∀ i, required c q i ≤ x i := by
  simp only [feasible, Set.mem_ofPred_eq, required, shortfall, max_le_iff, sub_le_iff_le_add']

/-- The canonical plan is feasible even without positive unit prices. -/
theorem required_feasible (c : I → ℝ) (q : ℝ) : required c q ∈ feasible c q :=
  feasible_iff.mpr fun _ ↦ le_rfl

variable [Fintype I]

/-- The exact excess expenditure is the price of unused additions. -/
theorem gap (p c x : I → ℝ) (q : ℝ) :
    cost p x - cost p (required c q) = ∑ i, p i * (x i - required c q i) := by
  simp only [cost, mul_sub, Finset.sum_sub_distrib]

theorem minimum_cost (hp : ∀ i, 0 ≤ p i) (hx : x ∈ feasible c q) :
    (∑ i, p i * max 0 (q - c i)) ≤ cost p x :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (feasible_iff.mp hx i) (hp i)

/-- Any oversizing in a least-cost plan must occur at a free stage. -/
theorem mem_maximizers_iff (hp : ∀ i, 0 ≤ p i) :
    x ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost p z) (feasible c q) ↔
      x ∈ feasible c q ∧ ∀ i, 0 < p i → x i = required c q i := by
  rw [Choice.mem_maximizers_ofUtility]
  have eq (hx : x ∈ feasible c q) : cost p x = cost p (required c q) ↔
      ∀ i, 0 < p i → x i = required c q i := by
    rw [← sub_eq_zero, gap, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hp i) (sub_nonneg.mpr (feasible_iff.mp hx i)))]
    constructor
    · intro h i hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne')
    · intro h i _
      rcases (hp i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul]
      · rw [h i hi, sub_self, mul_zero]
  constructor
  · rintro ⟨hx, best⟩
    exact ⟨hx, (eq hx).mp (le_antisymm
      (neg_le_neg_iff.mp (best (required_feasible c q))) (minimum_cost hp hx))⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy ↦ neg_le_neg ?_⟩
    rw [(eq hx).mpr h]
    exact minimum_cost hp hy

/-- Exact budget test, with an explicit witness at equality. -/
theorem affordable_iff (hp : ∀ i, 0 ≤ p i) (B : ℝ) :
    (∃ x ∈ feasible c q, cost p x ≤ B) ↔ (∑ i, p i * max 0 (q - c i)) ≤ B :=
  ⟨fun ⟨_, hx, hb⟩ ↦ (minimum_cost hp hx).trans hb,
    fun h ↦ ⟨_, required_feasible c q, h⟩⟩

/-- A target of six needs two additions at cost three and one at cost two. -/
example : (∃ x ∈ feasible (fun i : Bool ↦ if i then 4 else 5) 6,
    cost (fun i ↦ if i then 3 else 2) x ≤ 8) := by
  rw [affordable_iff (by intro i; cases i <;> norm_num)]
  norm_num [max_def]

end MathEconLibExamples.ChainExpansion
