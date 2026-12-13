/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Finite distributions and PMF composition

Public API pins, with no measurable-space assumptions, and derivations of the finite
point-mass and composition laws from Mathlib's PMF laws.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

example (μ : FinDist A) : FinDist.ofPMF μ.toPMF = μ :=
  FinDist.ofPMF_toPMF μ

example : Function.Injective (FinDist.toPMF (α := A)) :=
  FinDist.toPMF_injective

example [DecidableEq A] (a : A) : (FinDist.pure a).toPMF = PMF.pure a :=
  FinDist.toPMF_pure a

example (μ : FinDist A) (P : A → FinDist B) :
    (FinDist.finMixture μ P).toPMF = μ.toPMF.bind (fun a ↦ (P a).toPMF) :=
  FinDist.toPMF_finMixture μ P

/-- The left point-mass law follows from the corresponding Mathlib law. -/
example [DecidableEq A] (a : A) (P : A → FinDist B) :
    FinDist.finMixture (FinDist.pure a) P = P a := by
  apply FinDist.toPMF_injective
  rw [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.pure_bind]

/-- The right point-mass law follows from the corresponding Mathlib law. -/
example [DecidableEq A] (μ : FinDist A) :
    FinDist.finMixture μ FinDist.pure = μ := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.bind_pure]

/-- Associativity transfers from Mathlib even for three different finite types. -/
example (μ : FinDist A) (P : A → FinDist B) (Q : B → FinDist C) :
    FinDist.finMixture (FinDist.finMixture μ P) Q =
      FinDist.finMixture μ (fun a ↦ FinDist.finMixture (P a) Q) := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, PMF.bind_bind]
