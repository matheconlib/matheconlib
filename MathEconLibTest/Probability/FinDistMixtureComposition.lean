/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Finite-mixture composition through the public API

The tests cover point-mass identities, associativity, and averaging mixing weights. The
transition examples are a deterministic two-step flip and a stochastic two-step transition
with an absorbing state.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability

example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (P : A → FinDist B) :
    FinDist.finMixture (FinDist.pure a) P = P a :=
  FinDist.finMixture_pure_left a P

example {A : Type*} [Fintype A] [DecidableEq A] (μ : FinDist A) :
    FinDist.finMixture μ FinDist.pure = μ :=
  FinDist.finMixture_pure_right μ

example {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : FinDist A) (P : A → FinDist B) (Q : B → FinDist C) :
    FinDist.finMixture (FinDist.finMixture μ P) Q =
      FinDist.finMixture μ (fun a ↦ FinDist.finMixture (P a) Q) :=
  FinDist.finMixture_assoc μ P Q

/-- A deterministic flip returns every initial distribution to itself after two steps. -/
example (μ : FinDist Bool) :
    FinDist.finMixture (FinDist.finMixture μ (fun b ↦ FinDist.pure (!b)))
        (fun b ↦ FinDist.pure (!b)) = μ := by
  rw [FinDist.finMixture_assoc]
  have h : (fun b : Bool ↦ FinDist.finMixture (FinDist.pure (!b))
      (fun c : Bool ↦ FinDist.pure (!c))) = FinDist.pure := by
    funext b
    rw [FinDist.finMixture_pure_left]
    cases b <;> rfl
  rw [h, FinDist.finMixture_pure_right]

/-- State 0 persists with probability one half. State 1 is absorbing. -/
private noncomputable def stayProbability (s : Fin 2) : unitInterval :=
  if s = 0 then ⟨1 / 2, by constructor <;> norm_num⟩ else 0

private noncomputable def transition (s : Fin 2) : FinDist (Fin 2) :=
  FinDist.mixture (stayProbability s) (FinDist.pure 0) (FinDist.pure 1)

/-- Starting at 0, absorption by the second step has probability three quarters. -/
example :
    (FinDist.finMixture (FinDist.finMixture (FinDist.pure (0 : Fin 2)) transition)
      transition).pmf 1 = 3 / 4 := by
  rw [FinDist.finMixture_assoc, FinDist.finMixture_pure_left]
  change (FinDist.finMixture (transition 0) (fun s ↦
    FinDist.mixture (stayProbability s) (FinDist.pure (0 : Fin 2)) (FinDist.pure 1))).pmf 1 = 3 / 4
  rw [FinDist.finMixture_mixture_eq_mixture_expect, FinDist.mixture_pmf]
  norm_num [transition, stayProbability, FinDist.expect_mixture, FinDist.expect_pure,
    FinDist.pure_pmf, smul_eq_mul]
