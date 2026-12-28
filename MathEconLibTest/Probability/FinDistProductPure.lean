/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Dependent product laws

Under a product law, expectations of products of coordinate functions factor.

A profile of pure actions gives the point mass at that profile, hence evaluation of any
module-valued payoff. No nonemptiness assumption is needed beyond the supplied profile.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory

open scoped BigOperators

example {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
    (d : ∀ i, FinDist (A i)) (f : ∀ i, A i → ℝ) :
    (FinDist.productD d).expect (fun a ↦ ∏ i, f i (a i)) = ∏ i, (d i).expect (f i) :=
  FinDist.expect_productD_prod d f

variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {V : Type*} [AddCommMonoid V] [Module ℝ V]

example (a : ∀ i, A i) :
    FinDist.productD (fun i ↦ FinDist.pure (a i)) = FinDist.pure a :=
  FinDist.productD_pure a

/-- Pure independent strategies recover the original payoff, also for dependent action types. -/
example (G : StrategicGame I A V) (i : I) (a : ∀ j, A j) :
    G.finiteExpectedPayoff i (fun j ↦ FinDist.pure (a j)) = G.payoff i a := by
  unfold StrategicGame.finiteExpectedPayoff
  rw [FinDist.productD_pure, FinDist.expect_pure]

/-- The empty index case is still a point mass on the unique empty profile. -/
example (a : Empty → Bool) :
    FinDist.productD (fun i ↦ FinDist.pure (a i)) = FinDist.pure a :=
  FinDist.productD_pure a
