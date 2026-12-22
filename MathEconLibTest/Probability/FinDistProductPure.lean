/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Pure dependent product laws

A profile of pure actions gives the point mass at that profile, hence evaluation of any
module-valued payoff. No nonemptiness assumption is needed beyond the supplied profile.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory

variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {V : Type*} [AddCommMonoid V] [Module ℝ V]

example (a : ∀ i, A i) :
    FinDist.productD (fun i ↦ FinDist.pure (a i)) = FinDist.pure a :=
  FinDist.productD_pure a

/-- Pure independent strategies recover the original payoff, also for dependent action types. -/
example (G : StrategicGame I A V) (i : I) (a : ∀ j, A j) :
    G.finiteExpectedPayoff i (fun j ↦ FinDist.pure (a j)) = G.payoff i a :=
  G.finiteExpectedPayoff_pure i a

example (G : StrategicGame I A ℝ) (a : ∀ i, A i) :
    G.IsFiniteMixedNash (fun i ↦ FinDist.pure (a i)) ↔ G.IsNash a :=
  G.isFiniteMixedNash_pure_iff_isNash a

/-- The empty index case is still a point mass on the unique empty profile. -/
example (a : Empty → Bool) :
    FinDist.productD (fun i ↦ FinDist.pure (a i)) = FinDist.pure a :=
  FinDist.productD_pure a
