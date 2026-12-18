/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching.Classical.Marriage.DeferredAcceptanceComputable
import MathEconLib.Matching.Classical.Marriage.RankPreferences

/-!
# A blocked terminal matching with a stable alternative in the branch

Index `A, B, C` and `X, Y, Z` by `0, 1, 2`. Men `A` and `B` rank `X > Y > Z`,
and `C` ranks `Y > Z > X`. Woman `X` ranks `C > A > B`, and `Y` and `Z` rank
`A > B > C`. All partners are acceptable. With `(A, X)` excluded, the run adds
`(C, Y)` and stops at `AY, BX, CZ`. The seed pair blocks this terminal matching,
and the original market still has the stable matching `AY, BZ, CX` avoiding the seed.

Refining at `(A, X)` excludes `(B, X)` as well. Rerunning adds `(B, Y)` and `(C, Y)`
in the first update, then `(C, Z)` in the second, and stops at the stable alternative.

This is Scott Duke Kominers's example in the review of MathEconLib #561.
https://github.com/matheconlib/matheconlib/pull/561#pullrequestreview-6375576156
-/

namespace MathEconLibTest.Matching.SeededTerminalStability

open Function MathEconLib.Matching MathEconLib.Matching.MarriageMarket

private def profile : RankProfile 3 3 where
  manRank m := if m = 2 then (Equiv.swap 0 2).trans (Equiv.swap 0 1) else Equiv.refl _
  womanRank w := if w = 0 then (Equiv.swap 0 1).trans (Equiv.swap 0 2) else Equiv.refl _

private abbrev market := profile.toMarriageMarket

private def seed : Finset (Fin 3 × Fin 3) := {(0, 0)}

private def terminalRejections : Finset (Fin 3 × Fin 3) := {(0, 0), (2, 1)}

private theorem step_eq_of_finset {R S : Finset (Fin 3 × Fin 3)}
    (h : market.gsStepFinset R = S) :
    market.gsStep (R : Set (Fin 3 × Fin 3)) = (S : Set (Fin 3 × Fin 3)) := by
  rw [← MarriageMarket.coe_gsStepFinset, h]

private theorem seedStep :
    market.gsStep (seed : Set (Fin 3 × Fin 3)) = (terminalRejections : Set (Fin 3 × Fin 3)) :=
  step_eq_of_finset (by decide +kernel)

private theorem seededTerminalFixed :
    IsFixedPt market.gsStep (market.gsStep (seed : Set (Fin 3 × Fin 3))) := by
  have hfixed := step_eq_of_finset (R := terminalRejections) (S := terminalRejections)
    (by decide +kernel)
  change market.gsStep (market.gsStep (seed : Set (Fin 3 × Fin 3))) = _
  simp only [seedStep, hfixed]

private noncomputable def seededTerminal : Fin 3 ≃. Fin 3 :=
  market.gsMatchingAt (market.gsStep (seed : Set (Fin 3 × Fin 3))) seededTerminalFixed

private def expectedTerminal : Fin 3 ≃. Fin 3 :=
  (Equiv.swap (0 : Fin 3) 1).toPEquiv

private theorem matchingAt_eq_of_finset {R : Set (Fin 3 × Fin 3)}
    {hR : IsFixedPt market.gsStep R} {S : Finset (Fin 3 × Fin 3)} {μ : Fin 3 ≃. Fin 3}
    (hstate : R = (S : Set (Fin 3 × Fin 3)))
    (hpartners : ∀ m, market.bestMFinset m Sᶜ = μ m) :
    market.gsMatchingAt R hR = μ := by
  apply PEquiv.ext
  intro m
  rw [MarriageMarket.gsMatchingAt_apply, hstate, ← Finset.coe_compl,
    ← MarriageMarket.bestMFinset_eq_bestM]
  exact hpartners m

private theorem seededTerminal_eq : seededTerminal = expectedTerminal :=
  matchingAt_eq_of_finset seedStep (by decide +kernel)

private theorem seed_blocks_terminal : market.IsBlockingPair seededTerminal 0 0 := by
  rw [seededTerminal_eq]
  change RankProfile.rank (profile.manRank 0) (some 0) <
      RankProfile.rank (profile.manRank 0) (expectedTerminal 0) ∧
    RankProfile.rank (profile.womanRank 0) (some 0) <
      RankProfile.rank (profile.womanRank 0) (expectedTerminal.symm 0)
  decide +kernel

private def alternative : Fin 3 ≃. Fin 3 :=
  ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)).toPEquiv

private theorem stable_alternative : market.IsStableMatching alternative := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ∀ m, RankProfile.rank (profile.manRank m) (alternative m) ≤
      RankProfile.rank (profile.manRank m) none
    decide +kernel
  · change ∀ w, RankProfile.rank (profile.womanRank w) (alternative.symm w) ≤
      RankProfile.rank (profile.womanRank w) none
    decide +kernel
  · apply (market.unblocked_iff_no_blockingPair alternative).2
    change ∀ m w, ¬ (RankProfile.rank (profile.manRank m) (some w) <
        RankProfile.rank (profile.manRank m) (alternative m) ∧
      RankProfile.rank (profile.womanRank w) (some m) <
        RankProfile.rank (profile.womanRank w) (alternative.symm w))
    decide +kernel

example : ¬ market.IsStableMatching seededTerminal ∧
    ∃ μ, market.IsStableMatching μ ∧
      ∀ p ∈ (seed : Set (Fin 3 × Fin 3)), p ∉ market.graphOf μ := by
  refine ⟨?_, alternative, stable_alternative, ?_⟩
  · intro h
    exact (market.stable_gsMatchingAt_iterate_iff 1
      (seed : Set (Fin 3 × Fin 3)) seededTerminalFixed).1 h (0, 0) (by simp [seed])
      seed_blocks_terminal
  · intro p hp
    have hpair : p = (0, 0) := by simpa [seed] using hp
    rw [hpair, MarriageMarket.mem_graphOf]
    decide +kernel

private def refinedSeed : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0)}

private def refinedRoundOne : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (1, 1), (2, 1)}

private def refinedRejections : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)}

private theorem refinedSeed_eq :
    market.gsRefineSeed (seed : Set (Fin 3 × Fin 3)) 0 0 = (refinedSeed : Set (Fin 3 × Fin 3)) := by
  have hranks : ∀ m w : Fin 3,
      ((m, w) ∈ seed ∨ w = 0 ∧
        RankProfile.rank (profile.womanRank 0) (some 0) ≤
          RankProfile.rank (profile.womanRank 0) (some m)) ↔ (m, w) ∈ refinedSeed := by
    decide +kernel
  ext ⟨m, w⟩
  exact hranks m w

private theorem refinedTwoSteps :
    market.gsStep^[2] (market.gsRefineSeed (seed : Set (Fin 3 × Fin 3)) 0 0) =
      (refinedRejections : Set (Fin 3 × Fin 3)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, refinedSeed_eq,
    step_eq_of_finset (R := refinedSeed) (S := refinedRoundOne) (by decide +kernel)]
  exact step_eq_of_finset (by decide +kernel)

private theorem refinedTerminalFixed :
    IsFixedPt market.gsStep
      (market.gsStep^[2] (market.gsRefineSeed (seed : Set (Fin 3 × Fin 3)) 0 0)) := by
  rw [refinedTwoSteps]
  exact step_eq_of_finset (by decide +kernel)

private noncomputable def refinedTerminal : Fin 3 ≃. Fin 3 :=
  market.gsMatchingAt
    (market.gsStep^[2] (market.gsRefineSeed (seed : Set (Fin 3 × Fin 3)) 0 0)) refinedTerminalFixed

example : refinedTerminal = alternative ∧ market.IsStableMatching refinedTerminal := by
  have hmatching : refinedTerminal = alternative :=
    matchingAt_eq_of_finset refinedTwoSteps (by decide +kernel)
  exact ⟨hmatching, hmatching.symm ▸ stable_alternative⟩

end MathEconLibTest.Matching.SeededTerminalStability
