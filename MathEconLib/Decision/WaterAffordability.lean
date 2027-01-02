/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Essential water under a public spending limit

The program funds delivery of a minimum quantity to every enrolled household. Each connection
has a separate delivery limit. A credit pays part of the bill. The model takes enrollment
and the household spending limit as given and does not predict voluntary demand.
-/

@[expose] public section

namespace MathEconLib.Decision.WaterAffordability

/-- All quantities and bills refer to one service period. -/
structure Home (K : Type*) [Zero K] [LE K] where
  /-- Essential quantity. -/
  need : K
  /-- Maximum deliverable quantity. -/
  supply : K
  /-- Connection charge. -/
  fee : K
  /-- Unit charge. -/
  price : K
  /-- Amount available for this bill. -/
  funds : K
  need_nonneg : 0 ≤ need
  fee_nonneg : 0 ≤ fee
  price_nonneg : 0 ≤ price
  funds_nonneg : 0 ≤ funds

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Least bill credit for the essential quantity. -/
def credit (h : Home K) : K := max 0 (h.fee + h.price * h.need - h.funds)

variable (s : Finset ι) (h : ι → Home K)

/-- A delivery and nonnegative subsidy for each enrolled household. -/
def Covers (x aid : ι → K) : Prop :=
  ∀ i ∈ s, (h i).need ≤ x i ∧ x i ≤ (h i).supply ∧ 0 ≤ aid i ∧
    (h i).fee + (h i).price * x i ≤ (h i).funds + aid i

/-- Every admissible program must cover each household's own shortfall. -/
theorem credit_le {x aid : ι → K} (hp : Covers s h x aid) {i : ι} (hi : i ∈ s) :
    credit (h i) ≤ aid i := by
  obtain ⟨hx, _, ha, hb⟩ := hp i hi
  refine max_le ha ?_
  linarith only [hb, mul_le_mul_of_nonneg_left hx (h i).price_nonneg]

/-- The sum of individual shortfalls is sharp whenever delivery is possible. -/
theorem feasible_iff (budget : K) :
    (∃ x aid, Covers s h x aid ∧ ∑ i ∈ s, aid i ≤ budget) ↔
      (∀ i ∈ s, (h i).need ≤ (h i).supply) ∧ ∑ i ∈ s, credit (h i) ≤ budget := by
  constructor
  · rintro ⟨x, aid, hp, hb⟩
    exact ⟨fun i hi => (hp i hi).1.trans (hp i hi).2.1,
      (Finset.sum_le_sum fun _ hi => credit_le s h hp hi).trans hb⟩
  · rintro ⟨hs, hb⟩
    refine ⟨fun i => (h i).need, fun i => credit (h i), ?_, hb⟩
    intro i hi
    refine ⟨le_rfl, hs i hi, le_max_left _ _, ?_⟩
    rw [add_comm (h i).funds]
    exact sub_le_iff_le_add.mp (le_max_right _ _)

/-- At the minimum budget there is no scope to redirect aid between households. -/
theorem unique_credit {x aid : ι → K} (hp : Covers s h x aid)
    (hb : ∑ i ∈ s, aid i ≤ ∑ i ∈ s, credit (h i)) {i : ι} (hi : i ∈ s) :
    aid i = credit (h i) := by
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (credit_le s h hp hi)
  exact (not_lt_of_ge hb) (Finset.sum_lt_sum
    (fun _ hj => credit_le s h hp hj) ⟨i, hi, hlt⟩)

private def homes (cap : ℚ) (i : Bool) : Home ℚ :=
  if i then ⟨3, 3, 1, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  else ⟨4, cap, 1, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- A one-unit delivery shortfall at the second home cannot be covered by more money.
example (cap budget : ℚ) :
    (∃ x aid, Covers {true, false} (homes cap) x aid ∧
      ∑ i ∈ ({true, false} : Finset Bool), aid i ≤ budget) ↔ 4 ≤ cap ∧ 4 ≤ budget := by
  rw [feasible_iff]
  norm_num [Finset.sum_insert, credit, homes]

end MathEconLib.Decision.WaterAffordability
