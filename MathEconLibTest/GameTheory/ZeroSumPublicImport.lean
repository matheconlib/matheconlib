/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Public zero-sum saddle-point interface

Import only the library umbrella, so the worked examples cannot supply a missing public export.
These checks pin the zero-sum equivalence between Nash equilibria and saddle points of player 0's
payoff, for pure actions, finite weights, and probability measures. Each equivalence is used in
both directions. A concrete game gives the two players different action types.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability MeasureTheory

namespace MathEconLibTest.GameTheory.ZeroSumPublicImport

section Generic

variable {A : Fin 2 → Type*}

/-- Pure Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (hs : G.IsNash s) :
    (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) :=
  (G.isNash_iff_saddle_of_zeroSum hG s).1 hs

/-- The saddle inequalities give pure Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (h₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s)
    (h₁ : ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁)) :
    G.IsNash s :=
  (G.isNash_iff_saddle_of_zeroSum hG s).2 ⟨h₀, h₁⟩

/-- Mathlib's saddle-point view puts player 1's minimizing action first. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0) (s : ∀ i, A i) :
    G.IsNash s ↔ IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁)))
      (s 1) (s 0) :=
  G.isNash_iff_isSaddlePointOn_of_zeroSum hG s

/-- Finite mixed Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example [∀ i, Fintype (A i)] (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A} (hσ : G.IsFiniteMixedNash σ) :
    (∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).1 hσ

/-- The finite saddle inequalities give finite mixed Nash equilibrium of a zero-sum game. -/
example [∀ i, Fintype (A i)] (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    G.IsFiniteMixedNash σ :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).2 ⟨h₀, h₁⟩

variable [∀ i, MeasurableSpace (A i)]

/-- With integrable unilateral payoffs, mixed Nash equilibrium of a zero-sum game gives the saddle
inequalities for integrated payoffs. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.MixedStrategy A}
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))))
    (hσ : G.IsMixedNash σ) :
    (∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ) :=
  (G.isMixedNash_iff_saddle_of_zeroSum hG σ hint).1 hσ

/-- With integrable unilateral payoffs, the saddle inequalities for integrated payoffs give mixed
Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.MixedStrategy A}
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))))
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    G.IsMixedNash σ :=
  (G.isMixedNash_iff_saddle_of_zeroSum hG σ hint).2 ⟨h₀, h₁⟩

end Generic

/-! ### Different action types -/

/-- Player 0 has one action and player 1 chooses a Boolean; player 0 receives one when player 1
chooses `true`, and player 1 receives the negation. -/
def unitBoolGame : StrategicGame (Fin 2) ![Unit, Bool] ℝ where
  payoff i s :=
    if i = 0 then (bif (s 1 : Bool) then 1 else 0) else (bif (s 1 : Bool) then -1 else 0)

/-- The profile in which player 1 chooses `false`. -/
def unitFalse : ∀ i, ![Unit, Bool] i := (piFinTwoEquiv _).symm ((), false)

/-- Player 1's payoff in `unitBoolGame` is the negation of player 0's. -/
lemma unitBoolGame_zeroSum : unitBoolGame.payoff 1 = -unitBoolGame.payoff 0 := by
  funext s
  simp only [unitBoolGame, Pi.neg_apply, one_ne_zero, ite_false, ite_true]
  generalize (s 1 : Bool) = b
  cases b <;> norm_num

/-- The saddle inequalities show that player 1 choosing `false` is a Nash equilibrium. -/
example : unitBoolGame.IsNash unitFalse := by
  refine (unitBoolGame.isNash_iff_saddle_of_zeroSum unitBoolGame_zeroSum _).2 ⟨?_, ?_⟩
  · intro a₀
    simp [unitBoolGame, unitFalse, piFinTwoEquiv]
  · intro a₁
    have h : (unitFalse 1 : Bool) = false := rfl
    simp only [unitBoolGame, Function.update_self, h]
    cases a₁ <;> norm_num

end MathEconLibTest.GameTheory.ZeroSumPublicImport
