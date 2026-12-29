/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.PartnerCover
public import MathEconLibExamples.Matching.UnbalancedMarriage

/-!
# A tight report and a missing edge

In the three-by-two market the third man accepts woman zero but neither
woman accepts him. Only men zero and one conflict. Observing either one
suffices. Observing the third man instead leaves both outcomes possible.
-/

public section

open MathEconLib.Matching.MarriageMarket
open MathEconLibExamples.Matching.UnbalancedMarriage

namespace MathEconLibTest.Matching.PartnerCover

/-- A single reporter covers the only conflict. -/
theorem covers : market.partnerCoverBound {0} = some 2 := by decide

/-- Adding the always-single reporter contributes a factor of one. -/
theorem with_isolated : market.partnerCoverBound {0, 2} = some 2 := by decide

/-- The same number of reporters can miss the conflict. -/
theorem misses : market.partnerCoverBound {2} = none := by decide

/-- The product bound is attained. -/
theorem two_stable : Nat.card market.StableMatching = 2 := by
  apply Nat.le_antisymm
  · exact market.card_le_of_partnerCoverBound covers
  · let pick : Bool → market.StableMatching := fun b => if b then womenBest else menBest
    have inj : Function.Injective pick := by
      intro i j h
      cases i <;> cases j <;> simp_all [pick, outcomes_ne, Ne.symm outcomes_ne]
    simpa using Nat.card_le_card_of_injective pick inj

/-- Both stable outcomes give the same answer from the isolated reporter. -/
theorem isolated_report_fails :
    ¬ Function.Injective (fun μ : market.StableMatching =>
      fun i : ({2} : Set (Fin 3)) => μ.matching i.val) := by
  intro inj
  apply outcomes_ne
  apply inj
  funext i
  have h : i.val = 2 := i.property
  change womenBest.matching i.val = menBest.matching i.val
  rw [h]
  decide

end MathEconLibTest.Matching.PartnerCover
