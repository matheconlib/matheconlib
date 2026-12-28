/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
public import MathEconLib.GameTheory.Strategic.ZeroSum

/-!
# Mixed equilibria of zero-sum games are saddle points

Expected payoffs inherit the zero-sum property, because expectation commutes with negation. The
pure equivalence between Nash equilibria and saddle points of player 0's payoff therefore applies
to both mixed extensions. For finite weights, every unilateral replacement is admissible. For
probability measures, mixed Nash equilibrium only compares deviations with integrable payoffs, so
the equivalence assumes `StrategicGame.MixedDeviationsIntegrable`, integrability under every
unilateral replacement, as in `StrategicGame.isMixedNash_iff_isNash_of_integrable`.

## Main statements

* `StrategicGame.finiteExpectedPayoff_one_eq_neg_of_zeroSum`: Finite expected payoffs of a
  zero-sum game are zero-sum.
* `StrategicGame.mixedExtension_payoff_one_eq_neg_of_zeroSum`: Integrated payoffs of a zero-sum
  game are zero-sum. This identity holds without integrability.
* `StrategicGame.isFiniteMixedNash_iff_saddle_of_zeroSum`: Finite mixed Nash equilibrium is a
  saddle point of player 0's finite expected payoff.
* `StrategicGame.isMixedNash_iff_saddle_of_zeroSum`: With integrable unilateral payoffs, mixed Nash
  equilibrium is a saddle point of player 0's integrated payoff.

## Tags

zero-sum game, saddle point, mixed strategies, nash equilibrium
-/

@[expose] public section

open MeasureTheory MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {A : Fin 2 → Type*} {V : Type*}

section Finite

variable [∀ i, Fintype (A i)]

/-- Finite expected payoffs of a zero-sum game are zero-sum. -/
lemma finiteExpectedPayoff_one_eq_neg_of_zeroSum [AddCommGroup V] [Module ℝ V]
    (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.finiteExpectedPayoff 1 = -G.finiteExpectedPayoff 0 := by
  funext σ
  simp only [finiteExpectedPayoff, hG, FinDist.expect_neg, Pi.neg_apply]

/-- In a zero-sum two-player game, finite mixed Nash equilibrium is equivalent to the two saddle
inequalities for player 0's finite expected payoff. -/
theorem isFiniteMixedNash_iff_saddle_of_zeroSum [AddCommGroup V] [Module ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    (σ : FiniteMixedStrategy A) :
    G.IsFiniteMixedNash σ ↔
      (∀ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) :=
  G.finiteMixedExtension.isNash_iff_saddle_of_zeroSum
    (G.finiteExpectedPayoff_one_eq_neg_of_zeroSum hG) σ

end Finite

section Measurable

variable [∀ i, MeasurableSpace (A i)]

/-- Integrated payoffs of a zero-sum game are zero-sum. The identity holds for Lean's totalized
Bochner integral, which is zero for non-integrable payoffs, so it needs no integrability assumption.
Reading these values as expected payoffs requires integrability, which
`isMixedNash_iff_saddle_of_zeroSum` assumes. -/
lemma mixedExtension_payoff_one_eq_neg_of_zeroSum [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.mixedExtension.payoff 1 = -G.mixedExtension.payoff 0 := by
  funext σ
  simp only [mixedExtension, hG, Pi.neg_apply, integral_neg]

/-- In a zero-sum two-player game whose payoffs are integrable under every unilateral replacement
of the incumbent action laws (`MixedDeviationsIntegrable`), mixed Nash equilibrium is equivalent
to the two saddle inequalities for player 0's integrated payoff. -/
theorem isMixedNash_iff_saddle_of_zeroSum [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [PartialOrder V] [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V)
    (hG : G.payoff 1 = -G.payoff 0) (σ : MixedStrategy A)
    (hint : G.MixedDeviationsIntegrable σ) :
    G.IsMixedNash σ ↔
      (∀ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ) := by
  rw [G.isMixedNash_iff_isNash_of_integrable σ hint]
  exact G.mixedExtension.isNash_iff_saddle_of_zeroSum
    (G.mixedExtension_payoff_one_eq_neg_of_zeroSum hG) σ

end Measurable

end MathEconLib.GameTheory.StrategicGame
