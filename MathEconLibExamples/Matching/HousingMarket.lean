/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Matching.HousingMarket.StrategyProofness
public import MathEconLib.Matching.HousingMarket.StrictCoreUniqueness
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-!
# A core allocation outside the strict core

Three agents own one house each; agent `i` owns house `i`. Their rankings, best house first, are

* agent `0`: house `1`, house `2`, house `0`;
* agent `1`: house `0`, house `2`, house `1`;
* agent `2`: house `0`, house `1`, house `2`.

In the three-cycle, agents `0`, `1` and `2` receive houses `1`, `2` and `0`. Agents `0` and `2`
get their favorite houses, so a coalition in which every member strictly gains could contain only
agent `1`, who owns the house they like least. The three-cycle is therefore in the core. It is not
in the strict core: if agents `0` and `1` swap houses, agent `0` still receives house `1` and
agent `1` receives their favorite house.

The strict-core theorem for top trading cycles then determines the procedure's allocation: agents
`0` and `1` swap, and agent `2` keeps house `2`. By uniqueness, no other allocation is in the
strict core.

Finally, agent `0` misreports by ranking their own house first. Agent `0` then keeps house `0`, and
agents `1` and `2` swap. The misreport changes the house of agent `2`, and it leaves agent `0` with
the house they like least instead of their favorite.
-/

@[expose] public section

namespace MathEconLibExamples.Matching.HousingMarket

open MathEconLib.Matching

/-- Ranks of the three houses; higher is better. -/
def rank : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![2, 0, 1], ![2, 1, 0]]

theorem rank_injective : ∀ i, Function.Injective (rank i) := by
  decide

/-- The market in which agent `i` owns house `i` and prefers houses of higher rank. -/
def market : HousingMarket (Fin 3) (Fin 3) where
  endow := Equiv.refl _
  pref i := LinearOrder.lift' (rank i) (rank_injective i)

theorem market_lt_iff (i a b : Fin 3) : market.lt i a b ↔ rank i a < rank i b := Iff.rfl

theorem market_le_iff (i a b : Fin 3) : market.le i a b ↔ rank i a ≤ rank i b := Iff.rfl

/-- Agents `0`, `1` and `2` receive houses `1`, `2` and `0`. -/
def threeCycle : Fin 3 ≃ Fin 3 := finRotate 3

/-- Agents `0` and `1` swap houses and agent `2` keeps house `2`. -/
def swapZeroOne : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

/-- No coalition can make all of its members strictly better off than in the three-cycle. -/
theorem isInCore_threeCycle : market.IsInCore threeCycle := by
  intro S ⟨i, hi⟩ y hy hlt
  -- Only agent `1` can gain, so the coalition is `{1}`.
  have hone : ∀ j ∈ S, j = 1 := fun j hj ↦
    (by decide : ∀ j b, rank j (threeCycle j) < rank j b → j = 1) j (y j) (hlt j hj)
  obtain rfl := hone i hi
  -- The only house that agent `1` can reassign is their own.
  obtain ⟨j, hj, hjy⟩ := hy.mapsTo hi
  obtain rfl := hone j hj
  have := hlt 1 hi
  rw [← hjy] at this
  exact absurd this (by decide : ¬rank 1 (threeCycle 1) < rank 1 1)

/-- Agents `0` and `1` can reassign their two houses by swapping them. -/
theorem isReassignment_swapZeroOne : market.IsReassignment {0, 1} swapZeroOne := by
  have himage : market.endow '' {0, 1} = swapZeroOne '' {0, 1} := by
    simp [market, swapZeroOne, Set.pair_comm]
  rw [HousingMarket.IsReassignment, himage]
  exact swapZeroOne.injective.injOn.bijOn_image

/-- The swap by agents `0` and `1` leaves agent `0` as well off as in the three-cycle and makes
agent `1` strictly better off. -/
theorem not_isInStrictCore_threeCycle : ¬market.IsInStrictCore threeCycle := by
  intro h
  refine h {0, 1} ⟨0, by simp⟩ swapZeroOne isReassignment_swapZeroOne ⟨?_, 1, by simp, ?_⟩
  · rintro i (rfl | rfl) <;> rw [market_le_iff] <;> decide
  · rw [market_lt_iff]
    decide

/-- The strict core can be strictly smaller than the core. -/
theorem exists_isInCore_and_not_isInStrictCore :
    ∃ x, market.IsInCore x ∧ ¬market.IsInStrictCore x :=
  ⟨threeCycle, isInCore_threeCycle, not_isInStrictCore_threeCycle⟩

/-- In this market, top trading cycles swaps the houses of agents `0` and `1`. Both receive their
favorite houses, so any other allocation would be weakly blocked by the two of them. -/
theorem ttcAllocation_market : market.ttcAllocation = swapZeroOne := by
  have h := market.isInStrictCore_ttcAllocation {0, 1} ⟨0, by simp⟩ swapZeroOne
    isReassignment_swapZeroOne
  have key : ∀ x : Fin 3 ≃ Fin 3,
      ¬((∀ i ∈ ({0, 1} : Finset (Fin 3)), rank i (x i) ≤ rank i (swapZeroOne i)) ∧
        ∃ i ∈ ({0, 1} : Finset (Fin 3)), rank i (x i) < rank i (swapZeroOne i)) →
      x = swapZeroOne := by
    decide
  exact key _ (by simpa [market_le_iff, market_lt_iff] using h)

/-- The swap by agents `0` and `1` is the only strict-core allocation. -/
theorem isInStrictCore_market_iff (x : Fin 3 ≃ Fin 3) :
    market.IsInStrictCore x ↔ x = swapZeroOne := by
  rw [market.isInStrictCore_iff_eq_ttcAllocation, ttcAllocation_market]

/-! ## A misreport -/

/-- Reported ranks when agent `0` claims to like houses in the order `0`, `1`, `2`, and the others
are truthful. Higher is better. -/
def reportedRank : Fin 3 → Fin 3 → Fin 3 :=
  ![![2, 1, 0], ![2, 0, 1], ![2, 1, 0]]

theorem reportedRank_injective : ∀ i, Function.Injective (reportedRank i) := by
  decide

/-- Agent `0`'s misreport: house `0` is best and house `2` is worst. -/
@[instance_reducible]
def misreport : LinearOrder (Fin 3) :=
  LinearOrder.lift' (reportedRank 0) (reportedRank_injective 0)

/-- The market as reported when only agent `0` misreports. -/
def reportedMarket : HousingMarket (Fin 3) (Fin 3) where
  endow := market.endow
  pref := Function.update market.pref 0 misreport

theorem reportedMarket_le_iff (i a b : Fin 3) :
    reportedMarket.le i a b ↔ reportedRank i a ≤ reportedRank i b := by
  fin_cases i <;> rfl

theorem reportedMarket_lt_iff (i a b : Fin 3) :
    reportedMarket.lt i a b ↔ reportedRank i a < reportedRank i b := by
  fin_cases i <;> rfl

/-- Agents `1` and `2` swap houses and agent `0` keeps house `0`. -/
def swapOneTwo : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

/-- After the misreport, agent `0` keeps house `0`, and agents `1` and `2` swap. -/
theorem ttcAllocation_reportedMarket : reportedMarket.ttcAllocation = swapOneTwo := by
  have hzero := reportedMarket.individuallyRational_ttcAllocation 0
  have hswap : reportedMarket.IsReassignment {1, 2} swapOneTwo := by
    have himage : reportedMarket.endow '' {1, 2} = swapOneTwo '' {1, 2} := by
      simp [reportedMarket, market, swapOneTwo, Set.pair_comm]
    rw [HousingMarket.IsReassignment, himage]
    exact swapOneTwo.injective.injOn.bijOn_image
  have h := reportedMarket.isInStrictCore_ttcAllocation {1, 2} ⟨1, by simp⟩ swapOneTwo hswap
  have key : ∀ x : Fin 3 ≃ Fin 3, reportedRank 0 0 ≤ reportedRank 0 (x 0) →
      ¬((∀ i ∈ ({1, 2} : Finset (Fin 3)), reportedRank i (x i) ≤ reportedRank i (swapOneTwo i)) ∧
        ∃ i ∈ ({1, 2} : Finset (Fin 3)),
          reportedRank i (x i) < reportedRank i (swapOneTwo i)) →
      x = swapOneTwo := by
    decide
  exact key _ ((reportedMarket_le_iff 0 _ _).mp hzero)
    (by simpa [reportedMarket_le_iff, reportedMarket_lt_iff] using h)

/-- The outcome of the mechanism when agent `0` misreports and the others are truthful. -/
theorem ttcMechanism_outcome_misreport :
    (HousingMarket.ttcMechanism market.endow).outcome (Function.update market.pref 0 misreport) =
      swapOneTwo :=
  ttcAllocation_reportedMarket

/-- The misreport changes the house of agent `2`, and agent `0` strictly prefers the house received
when truthful. -/
theorem misreport_changes_other_and_hurts_self :
    reportedMarket.ttcAllocation 2 ≠ market.ttcAllocation 2 ∧
      market.lt 0 (reportedMarket.ttcAllocation 0) (market.ttcAllocation 0) := by
  rw [ttcAllocation_reportedMarket, ttcAllocation_market, market_lt_iff]
  decide

end MathEconLibExamples.Matching.HousingMarket
