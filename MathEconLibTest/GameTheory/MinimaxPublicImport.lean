/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib

/-!
# Public minimax interface

Import only the library umbrella, so the worked examples cannot supply a missing public export.
These checks pin the signatures of saddle-point existence, the two saddle-point value lemmas, and
the headline equality. The value lemmas take no `Nonempty` assumptions: the saddle point supplies
the mixed actions they need.
-/

@[expose] public section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.MinimaxPublicImport

section UnilateralExtrema

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]

example (G : StrategicGame I A ℝ) (k : I) (σ : StrategicGame.FiniteMixedStrategy A)
    (i : I) [DecidableEq (A i)] :
    (⨆ τ : FinDist (A i), G.finiteExpectedPayoff k (Function.update σ i τ)) =
      ⨆ a : A i, G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a)) :=
  G.iSup_finiteExpectedPayoff_update_eq_iSup_pure k σ i

example (G : StrategicGame I A ℝ) (k : I) (σ : StrategicGame.FiniteMixedStrategy A)
    (i : I) [DecidableEq (A i)] :
    (⨅ τ : FinDist (A i), G.finiteExpectedPayoff k (Function.update σ i τ)) =
      ⨅ a : A i, G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a)) :=
  G.iInf_finiteExpectedPayoff_update_eq_iInf_pure k σ i

end UnilateralExtrema

variable {A : Fin 2 → Type*} [∀ i, Fintype (A i)]

/-- Every finite two-player game with nonempty action sets has a mixed saddle point of player 0's
expected payoff. -/
example [∀ i, Nonempty (A i)] (G : StrategicGame (Fin 2) A ℝ) :
    ∃ σ : StrategicGame.FiniteMixedStrategy A,
      (∀ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) :=
  G.exists_saddlePoint_finiteExpectedPayoff

/-- A saddle point's payoff is player 0's security level. -/
example (G : StrategicGame (Fin 2) A ℝ) {σ : StrategicGame.FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    (⨆ σ' : StrategicGame.FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ' 1 τ)) = G.finiteExpectedPayoff 0 σ :=
  G.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁

/-- A saddle point's payoff is player 1's ceiling. -/
example (G : StrategicGame (Fin 2) A ℝ) {σ : StrategicGame.FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    (⨅ σ' : StrategicGame.FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ' 0 τ)) = G.finiteExpectedPayoff 0 σ :=
  G.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁

/-- The headline theorem equates the two security values; it is not a supremum of propositions. -/
example [∀ i, Nonempty (A i)] (G : StrategicGame (Fin 2) A ℝ) :
    (⨆ σ : StrategicGame.FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) =
      (⨅ σ : StrategicGame.FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ)) :=
  G.iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup

end MathEconLibTest.GameTheory.MinimaxPublicImport

end
