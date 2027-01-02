/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching.Classical.Marriage.DeferredAcceptanceComputable
import MathEconLib.Matching.Classical.Marriage.RankPreferences

/-!
# One acceptable receiver can be insufficient

Two proposers accept only receiver `0`. That receiver accepts both and prefers proposer `1`.
Proposer `0` has exactly one mutually acceptable receiver and is unmatched by deferred
acceptance, although the receiver side has three agents.
-/

namespace MathEconLibExamples.Matching.LocalAcceptability

open MathEconLib.Matching
open MarriageMarket

private def proposerRank : Option (Fin 3) → ℕ :=
  RankProfile.rank 1 ∘ Equiv.swap none (some 1)

private def receiverRank : Option (Fin 2) → ℕ :=
  RankProfile.rank (Equiv.swap 0 1)

private def market : MarriageMarket (Fin 2) (Fin 3) where
  prefM _ := LinearOrder.lift' (OrderDual.toDual ∘ proposerRank)
    ((RankProfile.rank_injective 1).comp (Equiv.swap none (some 1)).injective)
  prefW _ := RankProfile.rankOrder (Equiv.swap 0 1)

example :
    market.IsStableMatching market.galeShapleyComputable ∧
      market.galeShapleyComputable 0 = none ∧
      ∀ w, market.AcceptableM 0 w ∧ market.AcceptableW w 0 ↔ w = 0 := by
  refine ⟨market.stable_galeShapleyComputable, by decide +kernel, ?_⟩
  change ∀ w : Fin 3, proposerRank (some w) < proposerRank none ∧
    receiverRank (some 0) < receiverRank none ↔ w = 0
  decide +kernel

end MathEconLibExamples.Matching.LocalAcceptability
