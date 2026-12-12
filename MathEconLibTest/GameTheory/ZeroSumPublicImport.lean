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
payoff, for pure actions, finite weights, and probability measures, over a generic payoff type
with the assumptions each theorem states. Each equivalence is used in both directions, and the
negation lemmas behind the mixed versions are pinned too. The equal-value results are pinned
over a generic partial order: Mathlib's saddle points, saddle profiles of a two-player game,
Nash equilibria of a zero-sum game, and saddle profiles of the finite mixed extension. A concrete
game gives the two players different action types, with player 1's minimizing action first in
the saddle-point view.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability MeasureTheory

namespace MathEconLibTest.GameTheory.ZeroSumPublicImport

section Generic

variable {A : Fin 2 → Type*} {V : Type*}

section Value

/-- Two saddle points in the feasible sets give the same value, over any partial order. -/
example {E F β : Type*} [PartialOrder β] {X : Set E} {Y : Set F} {f : E → F → β} {a a' : E}
    {b b' : F} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ Y) (hb' : b' ∈ Y)
    (h : IsSaddlePointOn X Y f a b) (h' : IsSaddlePointOn X Y f a' b') : f a b = f a' b' :=
  h.value_eq ha ha' hb hb' h'

/-- Over a preordered payoff type, the saddle inequalities are Mathlib's `IsSaddlePointOn`, with
player 1's minimizing action first. -/
example [Preorder V] (G : StrategicGame (Fin 2) A V) (s : ∀ i, A i) :
    IsSaddlePointOn Set.univ Set.univ
        (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁))) (s 1) (s 0) ↔
      (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) :=
  G.isSaddlePointOn_payoff_zero_iff s

/-- Two saddle profiles give player 0 the same payoff, over any partial order and without the
zero-sum assumption. -/
example [PartialOrder V] (G : StrategicGame (Fin 2) A V) {s t : ∀ i, A i}
    (hs₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s)
    (hs₁ : ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁))
    (ht₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update t 0 a₀) ≤ G.payoff 0 t)
    (ht₁ : ∀ a₁ : A 1, G.payoff 0 t ≤ G.payoff 0 (Function.update t 1 a₁)) :
    G.payoff 0 s = G.payoff 0 t :=
  G.payoff_zero_eq_of_saddle hs₀ hs₁ ht₀ ht₁

/-- All Nash equilibria of a zero-sum game give player 0 the same payoff. -/
example [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (G : StrategicGame (Fin 2) A V)
    (hG : G.payoff 1 = -G.payoff 0) {s t : ∀ i, A i} (hs : G.IsNash s) (ht : G.IsNash t) :
    G.payoff 0 s = G.payoff 0 t :=
  G.payoff_zero_eq_of_isNash_of_zeroSum hG hs ht

/-- The saddle-profile adapter applies directly to the finite mixed extension. -/
example [∀ i, Fintype (A i)] [AddCommGroup V] [Module ℝ V] [PartialOrder V]
    (G : StrategicGame (Fin 2) A V) {σ τ : StrategicGame.FiniteMixedStrategy A}
    (hσ₀ : ∀ μ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 μ) ≤ G.finiteExpectedPayoff 0 σ)
    (hσ₁ : ∀ μ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 μ))
    (hτ₀ : ∀ μ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update τ 0 μ) ≤ G.finiteExpectedPayoff 0 τ)
    (hτ₁ : ∀ μ : FinDist (A 1),
      G.finiteExpectedPayoff 0 τ ≤ G.finiteExpectedPayoff 0 (Function.update τ 1 μ)) :
    G.finiteExpectedPayoff 0 σ = G.finiteExpectedPayoff 0 τ :=
  G.finiteMixedExtension.payoff_zero_eq_of_saddle hσ₀ hσ₁ hτ₀ hτ₁

end Value

section Pure

variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

/-- Pure Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (hs : G.IsNash s) :
    (∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s) ∧
      ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁) :=
  (G.isNash_iff_saddle_of_zeroSum hG s).1 hs

/-- The saddle inequalities give pure Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) {s : ∀ i, A i}
    (h₀ : ∀ a₀ : A 0, G.payoff 0 (Function.update s 0 a₀) ≤ G.payoff 0 s)
    (h₁ : ∀ a₁ : A 1, G.payoff 0 s ≤ G.payoff 0 (Function.update s 1 a₁)) :
    G.IsNash s :=
  (G.isNash_iff_saddle_of_zeroSum hG s).2 ⟨h₀, h₁⟩

/-- Mathlib's saddle-point view puts player 1's minimizing action first. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) (s : ∀ i, A i) :
    G.IsNash s ↔ IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : A 1) (a₀ : A 0) ↦ G.payoff 0 ((piFinTwoEquiv A).symm (a₀, a₁)))
      (s 1) (s 0) :=
  G.isNash_iff_isSaddlePointOn_of_zeroSum hG s

end Pure

section Finite

variable [∀ i, Fintype (A i)] [AddCommGroup V] [Module ℝ V]

/-- Finite expectation commutes with negation. -/
example {α : Type*} [Fintype α] (d : FinDist α) (f : α → V) : d.expect (-f) = -d.expect f :=
  d.expect_neg f

/-- Finite expected payoffs of a zero-sum game are zero-sum. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.finiteExpectedPayoff 1 = -G.finiteExpectedPayoff 0 :=
  G.finiteExpectedPayoff_one_eq_neg_of_zeroSum hG

variable [PartialOrder V] [IsOrderedAddMonoid V]

/-- Finite mixed Nash equilibrium of a zero-sum game gives the saddle inequalities. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A} (hσ : G.IsFiniteMixedNash σ) :
    (∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).1 hσ

/-- The finite saddle inequalities give finite mixed Nash equilibrium of a zero-sum game. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    G.IsFiniteMixedNash σ :=
  (G.isFiniteMixedNash_iff_saddle_of_zeroSum hG σ).2 ⟨h₀, h₁⟩

end Finite

section Measurable

variable [∀ i, MeasurableSpace (A i)] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integrated payoffs of a zero-sum game are zero-sum. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0) :
    G.mixedExtension.payoff 1 = -G.mixedExtension.payoff 0 :=
  G.mixedExtension_payoff_one_eq_neg_of_zeroSum hG

variable [PartialOrder V] [IsOrderedAddMonoid V]

/-- With integrable unilateral payoffs, mixed Nash equilibrium of a zero-sum game gives the saddle
inequalities for integrated payoffs. -/
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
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
example (G : StrategicGame (Fin 2) A V) (hG : G.payoff 1 = -G.payoff 0)
    {σ : StrategicGame.MixedStrategy A}
    (hint : ∀ i τ, Integrable (G.payoff i)
      (Measure.pi (fun j ↦ (Function.update σ i τ j : Measure (A j)))))
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    G.IsMixedNash σ :=
  (G.isMixedNash_iff_saddle_of_zeroSum hG σ hint).2 ⟨h₀, h₁⟩

end Measurable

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
lemma unitFalse_isNash : unitBoolGame.IsNash unitFalse := by
  refine (unitBoolGame.isNash_iff_saddle_of_zeroSum unitBoolGame_zeroSum _).2 ⟨?_, ?_⟩
  · intro a₀
    simp [unitBoolGame, unitFalse, piFinTwoEquiv]
  · intro a₁
    have h : (unitFalse 1 : Bool) = false := rfl
    simp only [unitBoolGame, Function.update_self, h]
    cases a₁ <;> norm_num

/-- Every Nash equilibrium of `unitBoolGame` gives player 0 the payoff of `unitFalse`, which is
zero. -/
example {s : ∀ i, ![Unit, Bool] i} (hs : unitBoolGame.IsNash s) : unitBoolGame.payoff 0 s = 0 :=
  (unitBoolGame.payoff_zero_eq_of_isNash_of_zeroSum unitBoolGame_zeroSum hs unitFalse_isNash).trans
    rfl

/-- With player 1's Boolean choice first and player 0's unit action second, every saddle point of
player 0's payoff has the value of the saddle point at `unitFalse`, which is zero. -/
example {b : Bool} {u : Unit}
    (h : IsSaddlePointOn Set.univ Set.univ
      (fun (a₁ : Bool) (a₀ : Unit) ↦
        unitBoolGame.payoff 0 ((piFinTwoEquiv ![Unit, Bool]).symm (a₀, a₁))) b u) :
    unitBoolGame.payoff 0 ((piFinTwoEquiv ![Unit, Bool]).symm (u, b)) = 0 :=
  (h.value_eq (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    ((unitBoolGame.isNash_iff_isSaddlePointOn_of_zeroSum unitBoolGame_zeroSum unitFalse).1
      unitFalse_isNash)).trans rfl


end MathEconLibTest.GameTheory.ZeroSumPublicImport
