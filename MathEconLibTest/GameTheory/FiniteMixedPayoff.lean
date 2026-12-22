/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Payoffs and Nash equilibria in finite mixed games

Mixed deviations average the payoffs of pure deviations. At Nash equilibrium, every action played
with positive probability maximizes the player's expected payoff.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.GameTheory MathEconLib.Probability

variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Type*} [∀ i, Fintype (A i)]
  {V : Type*} [AddCommMonoid V] [Module ℝ V]

example (σ : StrategicGame.FiniteMixedStrategy A) (i : I) [DecidableEq (A i)] (τ : FinDist (A i)) :
    FinDist.productD (Function.update σ i τ) =
      FinDist.finMixture τ (fun a ↦ FinDist.productD (Function.update σ i (FinDist.pure a))) :=
  FinDist.productD_update_eq_finMixture σ i τ

example (G : StrategicGame I A V) (k : I) (σ : StrategicGame.FiniteMixedStrategy A)
    (i : I) [DecidableEq (A i)] (τ : FinDist (A i)) :
    G.finiteExpectedPayoff k (Function.update σ i τ) =
      τ.expect (fun a ↦ G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a))) :=
  G.finiteExpectedPayoff_update_eq_expect k σ i τ

example [∀ i, DecidableEq (A i)] (G : StrategicGame I A ℝ)
    (σ : StrategicGame.FiniteMixedStrategy A) :
    G.IsFiniteMixedNash σ ↔ ∀ i a, 0 < (σ i).pmf a → ∀ b,
      G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure b)) ≤
        G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a)) :=
  G.isFiniteMixedNash_iff_support_max σ
