/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Public compact minimax interface

Import only the library umbrella. These checks pin the signatures of saddle-point existence, the
two saddle-point value lemmas, and the headline equality for continuous payoffs on compact action
spaces, then apply the headline equality to a game on the unit interval. They also pin the two
order-theoretic lemmas that compute a saddle point's value in a conditionally complete lattice.
The game-facing value lemmas take a payoff bound and measurability of player 0's payoff but no
topology and no `Nonempty` assumptions. On finite discrete action spaces, the saddle points and
both security values agree with those of the finite formulation, again without `Nonempty`
assumptions.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MeasureTheory

namespace MathEconLibTest.GameTheory.MinimaxCompactPublicImport

section Signatures

variable {A : Fin 2 → Type*} [∀ i, MeasurableSpace (A i)]

/-- A bounded measurable payoff's expected value at a saddle point is player 0's security level. -/
example (G : StrategicGame (Fin 2) A ℝ) (hbound : ∃ C, ∀ a, ‖G.payoff 0 a‖ ≤ C)
    (hmeas : Measurable (G.payoff 0)) {σ : StrategicGame.MixedStrategy A}
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    (⨆ σ' : StrategicGame.MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ' 1 τ)) = G.mixedExtension.payoff 0 σ :=
  G.iSup_iInf_mixedExtension_payoff_eq_of_saddlePoint hbound hmeas h₀ h₁

/-- A bounded measurable payoff's expected value at a saddle point is player 1's ceiling. -/
example (G : StrategicGame (Fin 2) A ℝ) (hbound : ∃ C, ∀ a, ‖G.payoff 0 a‖ ≤ C)
    (hmeas : Measurable (G.payoff 0)) {σ : StrategicGame.MixedStrategy A}
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    (⨅ σ' : StrategicGame.MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ' 0 τ)) = G.mixedExtension.payoff 0 σ :=
  G.iInf_iSup_mixedExtension_payoff_eq_of_saddlePoint hbound hmeas h₀ h₁

variable [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-- Continuity of player 0's payoff alone gives a mixed saddle point of player 0's expected
payoff. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : Continuous (G.payoff 0)) :
    ∃ σ : StrategicGame.MixedStrategy A,
      (∀ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ) :=
  G.exists_saddlePoint_mixedExtension_payoff hG

/-- The headline theorem equates the two security values; it is not a supremum of propositions. -/
example (G : StrategicGame (Fin 2) A ℝ) (hG : Continuous (G.payoff 0)) :
    (⨆ σ : StrategicGame.MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ 1 τ)) =
      (⨅ σ : StrategicGame.MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ)) :=
  G.iSup_iInf_mixedExtension_payoff_eq_iInf_iSup hG

end Signatures

section SaddlePointValues

variable {E F β : Type*} [ConditionallyCompleteLattice β] {f : E → F → β} {a : E} {b : F}

/-- At a global saddle point, the infimum of the suprema is the saddle value when each row is
bounded above. -/
example (h : IsSaddlePointOn Set.univ Set.univ f a b) (hf : ∀ x, BddAbove (Set.range (f x))) :
    ⨅ x, ⨆ y, f x y = f a b :=
  h.ciInf_ciSup_eq hf

/-- At a global saddle point, the supremum of the infima is the saddle value when each column is
bounded below. -/
example (h : IsSaddlePointOn Set.univ Set.univ f a b)
    (hf : ∀ y, BddBelow (Set.range (f · y))) :
    ⨆ y, ⨅ x, f x y = f a b :=
  h.ciSup_ciInf_eq hf

end SaddlePointValues

section Finite

variable {A : Fin 2 → Type*} [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, DiscreteMeasurableSpace (A i)]

/-- Finite-weight saddle points are exactly the saddle points of the measure profiles. -/
example (G : StrategicGame (Fin 2) A ℝ) (σ : StrategicGame.FiniteMixedStrategy A) :
    ((∀ τ : MathEconLib.Probability.FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : MathEconLib.Probability.FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) ↔
      (∀ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update (StrategicGame.toProbability σ) 0 τ) ≤
          G.mixedExtension.payoff 0 (StrategicGame.toProbability σ)) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (StrategicGame.toProbability σ) ≤
          G.mixedExtension.payoff 0 (Function.update (StrategicGame.toProbability σ) 1 τ) :=
  G.isSaddlePoint_finiteExpectedPayoff_iff_mixedExtension_payoff σ

/-- On finite action spaces, the measure-valued security level is the finite security level, with no
`Nonempty` assumptions. -/
example (G : StrategicGame (Fin 2) A ℝ) :
    (⨆ σ : StrategicGame.MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ 1 τ)) =
      (⨆ σ : StrategicGame.FiniteMixedStrategy A, ⨅ τ : MathEconLib.Probability.FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :=
  G.iSup_iInf_mixedExtension_payoff_eq_finiteExpectedPayoff

/-- On finite action spaces, the measure-valued security level is the finite minimax value. -/
example [∀ i, Nonempty (A i)] (G : StrategicGame (Fin 2) A ℝ) :
    (⨆ σ : StrategicGame.MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ 1 τ)) =
      (⨅ σ : StrategicGame.FiniteMixedStrategy A, ⨆ τ : MathEconLib.Probability.FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ)) := by
  rw [G.iSup_iInf_mixedExtension_payoff_eq_finiteExpectedPayoff,
    G.iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup]

/-- On finite action spaces, the measure-valued ceiling is the finite ceiling, with no `Nonempty`
assumptions. -/
example (G : StrategicGame (Fin 2) A ℝ) :
    (⨅ σ : StrategicGame.MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ)) =
      (⨅ σ : StrategicGame.FiniteMixedStrategy A, ⨆ τ : MathEconLib.Probability.FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ)) :=
  G.iInf_iSup_mixedExtension_payoff_eq_finiteExpectedPayoff

end Finite

/-- Both players choose a point of the unit interval, and player 0's payoff is the product of the
two choices. Player 1's payoff is arbitrary and discontinuous. -/
abbrev unitProduct : StrategicGame (Fin 2) (fun _ ↦ unitInterval) ℝ where
  payoff i a := if i = 0 then (a 0 : ℝ) * (a 1 : ℝ) else if (a 0 : ℝ) < 1 / 2 then 1 else 0

/-- The theorem applies to a game with a continuum of actions, without continuity of player 1's
payoff. -/
example :
    (⨆ σ : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval),
        ⨅ τ : ProbabilityMeasure unitInterval,
          unitProduct.mixedExtension.payoff 0 (Function.update σ 1 τ)) =
      (⨅ σ : StrategicGame.MixedStrategy (fun _ : Fin 2 ↦ unitInterval),
        ⨆ τ : ProbabilityMeasure unitInterval,
          unitProduct.mixedExtension.payoff 0 (Function.update σ 0 τ)) :=
  unitProduct.iSup_iInf_mixedExtension_payoff_eq_iInf_iSup (by simp only [↓reduceIte]; fun_prop)

end MathEconLibTest.GameTheory.MinimaxCompactPublicImport

end
