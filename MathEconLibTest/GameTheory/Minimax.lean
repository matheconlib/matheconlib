/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib
public import MathEconLibExamples

/-!
# Minimax theorem checks

These checks use von Neumann's minimax theorem through the library and examples umbrellas. They
apply the theorem to a game whose players have different numbers of actions. For matching pennies
and rock paper scissors, the checks use the canonical examples' uniform saddle points and show that
their payoffs agree with the minimax values derived from the theorem's unnamed saddle points. The
core signatures are pinned in `MinimaxPublicImport`, which imports only the library umbrella.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.Minimax

/-- Player 0 has two actions and player 1 has three; player 0's payoff is the difference of the
action indices. -/
abbrev twoByThree : StrategicGame (Fin 2) (fun i ↦ Fin (i + 2)) ℝ where
  payoff _ a := ((a 0 : ℕ) : ℝ) - ((a 1 : ℕ) : ℝ)

/-- The theorem applies when the players' action sets differ. -/
example :
    ⨆ σ : StrategicGame.FiniteMixedStrategy (fun i : Fin 2 ↦ Fin (i + 2)), ⨅ τ : FinDist (Fin 3),
        twoByThree.finiteExpectedPayoff 0 (Function.update σ 1 τ) =
      ⨅ σ : StrategicGame.FiniteMixedStrategy (fun i : Fin 2 ↦ Fin (i + 2)),
        ⨆ τ : FinDist (Fin 2), twoByThree.finiteExpectedPayoff 0 (Function.update σ 0 τ) :=
  twoByThree.iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup

section MatchingPennies

open MathEconLibExamples.GameTheory.MatchingPennies

/-- The uniform profile is a saddle point of matching pennies, and its expected payoff agrees with
the minimax value derived from the theorem's unnamed saddle point. -/
example :
    (∀ τ, matchingPennies.finiteExpectedPayoff p0 (Function.update uniformProfile p0 τ) ≤
        matchingPennies.finiteExpectedPayoff p0 uniformProfile) ∧
      (∀ τ, matchingPennies.finiteExpectedPayoff p0 uniformProfile ≤
        matchingPennies.finiteExpectedPayoff p0 (Function.update uniformProfile p1 τ)) ∧
      matchingPennies.finiteExpectedPayoff p0 uniformProfile =
        ⨆ σ : Fin 2 → FinDist (Fin 2), ⨅ τ : FinDist (Fin 2),
          matchingPennies.finiteExpectedPayoff p0 (Function.update σ p1 τ) := by
  obtain ⟨h₀, h₁⟩ := matchingPennies_uniform_saddle
  exact ⟨h₀, h₁, (matchingPennies_finiteExpectedPayoff_eq_zero_of_saddlePoint h₀ h₁).trans
    matchingPennies_minimax_value.1.symm⟩

/-- Pure and mixed security values differ: randomization closes the gap from `-1` to `1`. -/
example :
    (⨆ s : Fin 2 → Fin 2, ⨅ b : Fin 2, matchingPennies.payoff p0 (Function.update s p1 b)) <
        ⨆ σ : Fin 2 → FinDist (Fin 2), ⨅ τ : FinDist (Fin 2),
          matchingPennies.finiteExpectedPayoff p0 (Function.update σ p1 τ) ∧
      (⨅ σ : Fin 2 → FinDist (Fin 2), ⨆ τ : FinDist (Fin 2),
          matchingPennies.finiteExpectedPayoff p0 (Function.update σ p0 τ)) <
        ⨅ s : Fin 2 → Fin 2, ⨆ a : Fin 2, matchingPennies.payoff p0 (Function.update s p0 a) := by
  rw [matchingPennies_pure_security_values.1, matchingPennies_pure_security_values.2,
    matchingPennies_minimax_value.1, matchingPennies_minimax_value.2]
  norm_num

end MatchingPennies

section RockPaperScissors

open MathEconLibExamples.GameTheory.RockPaperScissors

/-- The uniform profile is a saddle point of rock paper scissors, and its expected payoff agrees
with the minimax value derived from symmetry and the theorem's unnamed saddle point. -/
example :
    (∀ τ, rockPaperScissors.finiteExpectedPayoff p0 (Function.update uniformProfile p0 τ) ≤
        rockPaperScissors.finiteExpectedPayoff p0 uniformProfile) ∧
      (∀ τ, rockPaperScissors.finiteExpectedPayoff p0 uniformProfile ≤
        rockPaperScissors.finiteExpectedPayoff p0 (Function.update uniformProfile p1 τ)) ∧
      rockPaperScissors.finiteExpectedPayoff p0 uniformProfile =
        ⨆ σ : Fin 2 → FinDist (Fin 3), ⨅ τ : FinDist (Fin 3),
          rockPaperScissors.finiteExpectedPayoff p0 (Function.update σ p1 τ) := by
  obtain ⟨h₀, h₁⟩ := rockPaperScissors_uniform_saddle
  exact ⟨h₀, h₁, (rockPaperScissors_finiteExpectedPayoff_eq_zero_of_saddlePoint h₀ h₁).trans
    rockPaperScissors_minimax_value.1.symm⟩

end RockPaperScissors

end MathEconLibTest.GameTheory.Minimax

end
