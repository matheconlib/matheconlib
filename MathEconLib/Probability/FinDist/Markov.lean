/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Finite Markov iteration

A transition is a family of finite laws on the state type. One step is the existing finite
mixture; multiple steps use Mathlib's ordinary function iteration. Stationarity is the
equation `finMixture μ P = μ`, with no separate carrier or predicate.

This file contains finite-horizon identities, not a stationary-law existence or convergence
theorem. The measurable-kernel correspondence belongs in the kernel layer.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist.Markov

variable {α : Type*} [Fintype α]

/-- Advance the law by one transition. -/
def step (P : α → FinDist α) (μ : FinDist α) : FinDist α :=
  FinDist.finMixture μ P

/-- One Markov step is the existing finite mixture, with the transition supplied first. -/
theorem step_eq_finMixture (P : α → FinDist α) (μ : FinDist α) :
    step P μ = FinDist.finMixture μ P := rfl

/-- Advance a law by `n` transitions, using ordinary function iteration. -/
def iterStep (P : α → FinDist α) (n : ℕ) (μ : FinDist α) : FinDist α :=
  (step P)^[n] μ

/-- At horizon zero the initial law is unchanged. -/
@[simp] theorem iterStep_zero (P : α → FinDist α) (μ : FinDist α) :
    iterStep P 0 μ = μ := rfl

/-- Advancing one additional period applies the transition to the current law. -/
theorem iterStep_succ (P : α → FinDist α) (n : ℕ) (μ : FinDist α) :
    iterStep P (n + 1) μ = step P (iterStep P n μ) :=
  Function.iterate_succ_apply' (step P) n μ

/-- Successive horizons compose by adding their lengths. -/
theorem iterStep_add (P : α → FinDist α) (m n : ℕ) (μ : FinDist α) :
    iterStep P (m + n) μ = iterStep P m (iterStep P n μ) :=
  Function.iterate_add_apply (step P) m n μ

/-- The stationarity equation is equivalent to the coordinatewise balance equations. -/
theorem stationary_iff_pmf (P : α → FinDist α) (μ : FinDist α) :
    FinDist.finMixture μ P = μ ↔ ∀ t, (∑ s, μ.pmf s * (P s).pmf t) = μ.pmf t := by
  constructor
  · intro h t
    rw [← FinDist.finMixture_pmf, h]
  · intro h
    apply FinDist.ext
    intro t
    rw [FinDist.finMixture_pmf]
    exact h t

/-- A law is stationary exactly when every finite-horizon iterate leaves it unchanged. -/
theorem stationary_iff_iterStep (P : α → FinDist α) (μ : FinDist α) :
    FinDist.finMixture μ P = μ ↔ ∀ n, iterStep P n μ = μ := by
  constructor
  · intro h n
    exact Function.iterate_fixed (f := step P) h n
  · intro h
    have h₁ : iterStep P (0 + 1) μ = μ := h 1
    rwa [iterStep_succ, iterStep_zero, step_eq_finMixture] at h₁

end MathEconLib.Probability.FinDist.Markov
