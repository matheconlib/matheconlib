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

The point-mass identities and associativity describe composition of finite transition rows.
The tests cover different index types, a deterministic two-step flip, and a stochastic
two-step transition with an absorbing state.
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

/-- State 0 persists with probability one half, otherwise transitions to absorbing state 1. -/
private noncomputable def transition (s : Fin 2) : FinDist (Fin 2) :=
  if s = 0 then
    FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)
  else FinDist.pure 1

/-- Starting at 0, absorption by the second step has probability three quarters. -/
example :
    (FinDist.finMixture (FinDist.finMixture (FinDist.pure (0 : Fin 2)) transition)
      transition).pmf 1 = 3 / 4 := by
  rw [FinDist.finMixture_assoc, FinDist.finMixture_pure_left]
  -- Expand the public pmf equation before simplification can erase the pmf head.
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two]
  have h00 : (transition 0).pmf 0 = 1 / 2 := by
    rw [transition, ite_eq_left rfl, FinDist.mixture_pmf, FinDist.pure_pmf_self,
      FinDist.pure_pmf_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  have h01 : (transition 0).pmf 1 = 1 / 2 := by
    rw [transition, ite_eq_left rfl, FinDist.mixture_pmf,
      FinDist.pure_pmf_of_ne (by decide : (0 : Fin 2) ≠ 1), FinDist.pure_pmf_self]
    norm_num
  have h11 : (transition 1).pmf 1 = 1 := by
    rw [transition, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), FinDist.pure_pmf_self]
  rw [h00, h01, h11]
  norm_num
