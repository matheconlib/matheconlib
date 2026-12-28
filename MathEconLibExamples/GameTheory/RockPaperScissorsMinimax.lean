/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Minimax
public import MathEconLibExamples.GameTheory.RockPaperScissors

/-!
# The minimax value of rock paper scissors

Rock paper scissors is symmetric: exchanging the two players' mixed actions negates player 0's
expected payoff, so player 0's expected payoff is zero whenever both players use the same mixed
action. Von Neumann's minimax theorem supplies a saddle point of player 0's expected payoff without
computing optimal mixed actions. Replacing player 0's saddle action by player 1's, and player 1's
by player 0's, bounds the saddle payoff below and above by zero. Player 0's security level and
player 1's ceiling are therefore both zero.

## Main statements

* `rockPaperScissors_finiteExpectedPayoff_swap`: Exchanging the players' mixed actions negates
  player 0's expected payoff.
* `rockPaperScissors_finiteExpectedPayoff_eq_zero_of_saddlePoint`: Player 0's expected payoff is
  zero at every saddle point.
* `rockPaperScissors_minimax_value`: Player 0's mixed security level and player 1's ceiling are
  zero.

## Tags

rock-paper-scissors, minimax theorem, symmetric games, zero-sum games, saddle points
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.RockPaperScissors

/-- Exchanging the two players' mixed actions negates player 0's expected payoff. -/
theorem rockPaperScissors_finiteExpectedPayoff_swap (x y : FinDist (Fin 3)) :
    rockPaperScissors.finiteExpectedPayoff p0 ![y, x] =
      -rockPaperScissors.finiteExpectedPayoff p0 ![x, y] := by
  simp only [expectedPayoff_p0_closed, expectedPayoff_p0, p0, p1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Player 0's expected payoff is zero when both players use the same mixed action. -/
private lemma finiteExpectedPayoff_p0_diag (x : FinDist (Fin 3)) :
    rockPaperScissors.finiteExpectedPayoff p0 ![x, x] = 0 := by
  linarith [rockPaperScissors_finiteExpectedPayoff_swap x x]

/-- Player 0's expected payoff is zero at every saddle point: player 0's deviation to player 1's
saddle action yields zero, and so does player 1's deviation to player 0's. -/
theorem rockPaperScissors_finiteExpectedPayoff_eq_zero_of_saddlePoint
    {σ : Fin 2 → FinDist (Fin 3)}
    (h₀ : ∀ τ, rockPaperScissors.finiteExpectedPayoff p0 (Function.update σ p0 τ) ≤
      rockPaperScissors.finiteExpectedPayoff p0 σ)
    (h₁ : ∀ τ, rockPaperScissors.finiteExpectedPayoff p0 σ ≤
      rockPaperScissors.finiteExpectedPayoff p0 (Function.update σ p1 τ)) :
    rockPaperScissors.finiteExpectedPayoff p0 σ = 0 := by
  have hlow : Function.update σ p0 (σ p1) = ![σ p1, σ p1] := by
    funext i
    fin_cases i <;> simp [p0, p1]
  have hhigh : Function.update σ p1 (σ p0) = ![σ p0, σ p0] := by
    funext i
    fin_cases i <;> simp [p0, p1]
  have h₀' := h₀ (σ p1)
  have h₁' := h₁ (σ p0)
  rw [hlow, finiteExpectedPayoff_p0_diag] at h₀'
  rw [hhigh, finiteExpectedPayoff_p0_diag] at h₁'
  exact le_antisymm h₁' h₀'

/-- **Rock paper scissors has minimax value zero.** Von Neumann's minimax theorem supplies a saddle
point, at which symmetry forces player 0's expected payoff to be zero; hence player 0's security
level and player 1's ceiling are both zero. -/
theorem rockPaperScissors_minimax_value :
    ⨆ σ : Fin 2 → FinDist (Fin 3), ⨅ τ : FinDist (Fin 3),
        rockPaperScissors.finiteExpectedPayoff p0 (Function.update σ p1 τ) = 0 ∧
      ⨅ σ : Fin 2 → FinDist (Fin 3), ⨆ τ : FinDist (Fin 3),
        rockPaperScissors.finiteExpectedPayoff p0 (Function.update σ p0 τ) = 0 := by
  obtain ⟨σ, h₀, h₁⟩ := rockPaperScissors.exists_saddlePoint_finiteExpectedPayoff
  have hσ := rockPaperScissors_finiteExpectedPayoff_eq_zero_of_saddlePoint h₀ h₁
  exact ⟨(rockPaperScissors.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans hσ,
    (rockPaperScissors.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁).trans hσ⟩

end MathEconLibExamples.GameTheory.RockPaperScissors
