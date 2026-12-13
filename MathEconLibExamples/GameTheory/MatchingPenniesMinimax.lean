/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
public import MathEconLibExamples.GameTheory.MatchingPennies
import MathEconLib.GameTheory.Strategic.ZeroSum

/-!
# The minimax value of matching pennies

Apply von Neumann's minimax theorem to the canonical matching-pennies game. The uniform
profile is a saddle point with zero expected payoff because both heads biases are zero. Every
saddle point has that payoff, so player 0's security level and player 1's ceiling are both zero.

Pure actions have no such common value. Player 1 can mismatch whichever coin player 0 shows, and
player 0 can match whichever coin player 1 shows, so player 0's pure security level is `-1` while
player 1's pure ceiling is `1`. The minimax theorem relies on the convexity that independent
randomization provides.

## Main statements

* `matchingPennies_finiteExpectedPayoff_eq_zero_of_saddlePoint`: Player 0's expected payoff is
  zero at every saddle point.
* `matchingPennies_minimax_value`: Player 0's mixed security level and player 1's ceiling are zero.
* `matchingPennies_pure_security_values`: In pure actions, player 0's security level is `-1` and
  player 1's ceiling is `1`.

## Tags

matching pennies, minimax theorem, zero-sum games, mixed strategies, saddle points
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.MatchingPennies

/-- Player 0's expected payoff is zero at every saddle point. -/
theorem matchingPennies_finiteExpectedPayoff_eq_zero_of_saddlePoint
    {σ : Fin 2 → FinDist (Fin 2)}
    (h₀ : ∀ τ, matchingPennies.finiteExpectedPayoff p0 (Function.update σ p0 τ) ≤
      matchingPennies.finiteExpectedPayoff p0 σ)
    (h₁ : ∀ τ, matchingPennies.finiteExpectedPayoff p0 σ ≤
      matchingPennies.finiteExpectedPayoff p0 (Function.update σ p1 τ)) :
    matchingPennies.finiteExpectedPayoff p0 σ = 0 := by
  have h := matchingPennies.finiteMixedExtension.payoff_zero_eq_of_saddle
    (s := σ) (t := uniformProfile) h₀ h₁
    matchingPennies_uniform_saddle.1 matchingPennies_uniform_saddle.2
  refine h.trans ?_
  change matchingPennies.finiteExpectedPayoff p0 uniformProfile = 0
  simp [expectedPayoff_p0_closed, headsBias, uniformProfile]

/-- **Matching pennies has minimax value zero.** Von Neumann's minimax theorem supplies a saddle
point, at which player 0's expected payoff is zero; hence player 0's security level and player 1's
ceiling are both zero. -/
theorem matchingPennies_minimax_value :
    ⨆ σ : Fin 2 → FinDist (Fin 2), ⨅ τ : FinDist (Fin 2),
        matchingPennies.finiteExpectedPayoff p0 (Function.update σ p1 τ) = 0 ∧
      ⨅ σ : Fin 2 → FinDist (Fin 2), ⨆ τ : FinDist (Fin 2),
        matchingPennies.finiteExpectedPayoff p0 (Function.update σ p0 τ) = 0 := by
  obtain ⟨σ, h₀, h₁⟩ := matchingPennies.exists_saddlePoint_finiteExpectedPayoff
  have hσ := matchingPennies_finiteExpectedPayoff_eq_zero_of_saddlePoint h₀ h₁
  exact ⟨(matchingPennies.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans hσ,
    (matchingPennies.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans hσ⟩

/-- Player 1 can mismatch any coin of player 0, the worst pure outcome for player 0. -/
private lemma iInf_payoff_p0_update_p1 (s : Fin 2 → Fin 2) :
    ⨅ b : Fin 2, matchingPennies.payoff p0 (Function.update s p1 b) = -1 := by
  apply le_antisymm
  · exact ciInf_le_of_le (Set.finite_range _).bddBelow (s p0 + 1) (by simp [p0, p1])
  · refine le_ciInf fun b ↦ ?_
    dsimp only
    split_ifs <;> norm_num

/-- Player 0 can match any coin of player 1, the best pure outcome for player 0. -/
private lemma iSup_payoff_p0_update_p0 (s : Fin 2 → Fin 2) :
    ⨆ a : Fin 2, matchingPennies.payoff p0 (Function.update s p0 a) = 1 := by
  apply le_antisymm
  · refine ciSup_le fun a ↦ ?_
    dsimp only
    split_ifs <;> norm_num
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove (s p1) (by simp [p0, p1])

/-- **Pure actions give no common value.** Player 0's pure security level is `-1` and player 1's
pure ceiling is `1`. -/
theorem matchingPennies_pure_security_values :
    ⨆ s : Fin 2 → Fin 2, ⨅ b : Fin 2, matchingPennies.payoff p0 (Function.update s p1 b) = -1 ∧
      ⨅ s : Fin 2 → Fin 2, ⨆ a : Fin 2, matchingPennies.payoff p0 (Function.update s p0 a) = 1 :=
  ⟨(iSup_congr iInf_payoff_p0_update_p1).trans ciSup_const,
    (iInf_congr iSup_payoff_p0_update_p0).trans ciInf_const⟩

end MathEconLibExamples.GameTheory.MatchingPennies
