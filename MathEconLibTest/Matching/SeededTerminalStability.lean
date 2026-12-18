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

private theorem seededTerminal_eq : seededTerminal = expectedTerminal := by
  have hmenu :
      ((Finset.univ \ terminalRejections : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) =
        (terminalRejections : Set (Fin 3 × Fin 3))ᶜ := by
    ext p
    simp
  have hpartners : ∀ m, market.bestMFinset m (Finset.univ \ terminalRejections) =
      expectedTerminal m := by
    decide +kernel
  apply PEquiv.ext
  intro m
  rw [seededTerminal, MarriageMarket.gsMatchingAt_apply, seedStep, ← hmenu,
    ← MarriageMarket.bestMFinset_eq_bestM]
  exact hpartners m

private theorem seed_blocks_terminal : market.IsBlockingPair seededTerminal 0 0 := by
  rw [seededTerminal_eq]
  change RankProfile.rank (profile.manRank 0) (some 0) <
      RankProfile.rank (profile.manRank 0) (expectedTerminal 0) ∧
    RankProfile.rank (profile.womanRank 0) (some 0) <
      RankProfile.rank (profile.womanRank 0) (expectedTerminal.symm 0)
  decide +kernel

private def alternative : Fin 3 ≃. Fin 3 :=
  ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)).toPEquiv

example : ¬ market.IsStableMatching seededTerminal ∧
    ∃ μ, market.IsStableMatching μ ∧
      ∀ p ∈ (seed : Set (Fin 3 × Fin 3)), p ∉ market.graphOf μ := by
  refine ⟨?_, alternative, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro h
    exact (market.stable_gsMatchingAt_iterate_iff 1
      (seed : Set (Fin 3 × Fin 3)) seededTerminalFixed).1 h (0, 0) (by simp [seed])
      seed_blocks_terminal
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
  · intro p hp
    have hpair : p = (0, 0) := by simpa [seed] using hp
    rw [hpair, MarriageMarket.mem_graphOf]
    decide +kernel

end MathEconLibTest.Matching.SeededTerminalStability
