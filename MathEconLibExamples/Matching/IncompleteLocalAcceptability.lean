/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching.Classical.Marriage.IncompleteRankPreferencesDA

/-!
# Local acceptability and outside ranks in a two-by-two market

Proposer `0` ranks receiver `0` first, then the outside option, then receiver `1`.
Receiver `0` prefers the outside option to proposer `0`. Proposer `1` has two
mutually acceptable receivers and is matched. Proposer `0` ends unmatched at
their own outside rank of two.
-/

namespace MathEconLibExamples.Matching.IncompleteLocalAcceptability

open MathEconLib.Matching.MarriageMarket

private def profile : IncompleteRankProfile 2 2 where
  manRank i :=
    if i = 0 then (Equiv.swap none (some 1)).trans (OptionalRanking.ofComplete 1)
    else OptionalRanking.ofComplete 1
  womanRank j :=
    if j = 0 then
      (Equiv.swap none (some 0)).trans (OptionalRanking.ofComplete (Equiv.swap 0 1))
    else OptionalRanking.ofComplete 1

example : (profile.toMarriageMarket.galeShapleyComputable 1).isSome := by
  refine Unblocked.isSome_of_card_le_mutuallyAcceptable profile.toMarriageMarket
    profile.toMarriageMarket.stable_galeShapleyComputable.2 1 Finset.univ (by simp) ?_
  intro w hw
  clear hw
  rw [IncompleteRankProfile.toMarriageMarket_acceptableM,
    IncompleteRankProfile.toMarriageMarket_acceptableW]
  revert w
  decide +kernel

example : profile.toMarriageMarket.galeShapleyComputable 0 = none := by
  decide +kernel

example :
    (profile.manRank 0).rank (profile.toMarriageMarket.galeShapleyComputable 0) = 2 := by
  decide +kernel

end MathEconLibExamples.Matching.IncompleteLocalAcceptability
