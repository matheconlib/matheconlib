/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
import MathEconLibExamples.Matching.HousingMarket

/-!
# Housing market regressions

Checks of the three-agent example and of boundary markets: no agents, a single agent, and agents
who already own their favorite houses.
-/

open MathEconLib.Matching

namespace MathEconLibTest.Matching.HousingMarket

section Example

open MathEconLibExamples.Matching.HousingMarket

example : ∃ x, market.IsInCore x ∧ ¬market.IsInStrictCore x :=
  exists_isInCore_and_not_isInStrictCore

example : market.IndividuallyRational threeCycle := isInCore_threeCycle.individuallyRational

/-- The three-cycle is Pareto efficient, so Pareto efficiency and core membership together do not
imply strict-core membership. -/
example : market.IsParetoEfficient threeCycle := by
  rw [HousingMarket.isParetoEfficient_iff]
  exact (by decide : ∀ y : Fin 3 ≃ Fin 3,
    ¬((∀ i, rank i (threeCycle i) ≤ rank i (y i)) ∧ ∃ i, rank i (threeCycle i) < rank i (y i)))

/-- The endowment is individually rational but not in the core: agents `0` and `1` both gain by
swapping. -/
example : market.IndividuallyRational market.endow ∧ ¬market.IsInCore market.endow := by
  refine ⟨fun i ↦ (market_le_iff i _ _).mpr le_rfl, fun h ↦ ?_⟩
  refine h {0, 1} ⟨0, by simp⟩ swapZeroOne isReassignment_swapZeroOne ?_
  rintro i (rfl | rfl) <;> rw [market_lt_iff] <;> decide

example : market.ttcAllocation 0 = 1 ∧ market.ttcAllocation 1 = 0 ∧
    market.ttcAllocation 2 = 2 := by
  rw [ttcAllocation_market]
  decide

example : market.remainingAgents 3 = ∅ := market.remainingAgents_eq_empty (by simp)

end Example

section Boundary

variable {I H : Type*} (mkt : HousingMarket I H)

/-- With no agents, every allocation is in the strict core. -/
example [IsEmpty I] (x : I ≃ H) : mkt.IsInStrictCore x :=
  fun _ hS ↦ isEmptyElim hS.some

/-- A single agent keeps the only house. -/
example [Unique I] (i : I) : mkt.ttcAllocation i = mkt.endow i := by
  rw [mkt.ttcAllocation_apply, Subsingleton.elim (mkt.ttcOwner i) i]

/-- Agents who already own their favorite houses keep them. -/
example [Fintype I] (h : ∀ i a, mkt.le i a (mkt.endow i)) : mkt.ttcAllocation = mkt.endow := by
  ext i
  let := mkt.pref i
  exact le_antisymm (h i _) (mkt.individuallyRational_ttcAllocation i)

end Boundary

end MathEconLibTest.Matching.HousingMarket
