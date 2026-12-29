/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Markov public API and finite-horizon regressions

The identity and flip illustrate that existence of a fixed point is not an assertion of
uniqueness or convergence. A distinct employment calibration checks exact signed errors
at every finite horizon.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability
open FinDist.Markov
open scoped BigOperators

namespace MathEconLibTest.MarkovPublicImport

variable {α : Type*} [Fintype α]

example (P : α → FinDist α) (μ : FinDist α) :
    step P μ = FinDist.finMixture μ P := step_eq_finMixture P μ

example (P : α → FinDist α) (μ : FinDist α) (n : ℕ) :
    iterStep P n μ = (step P)^[n] μ := rfl

example (P : α → FinDist α) (μ : FinDist α) :
    iterStep P 0 μ = μ := iterStep_zero P μ

example (P : α → FinDist α) (μ : FinDist α) (m n : ℕ) :
    iterStep P (m + n) μ = iterStep P m (iterStep P n μ) := iterStep_add P m n μ

example (P : α → FinDist α) (μ : FinDist α) :
    FinDist.finMixture μ P = μ ↔
      ∀ t, (∑ s, μ.pmf s * (P s).pmf t) = μ.pmf t :=
  stationary_iff_pmf P μ

example (P : α → FinDist α) (μ : FinDist α) :
    FinDist.finMixture μ P = μ ↔ ∀ n, iterStep P n μ = μ :=
  stationary_iff_iterStep P μ

/-- The shared expectation theorem applies directly to one transition. -/
example {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (P : α → FinDist α) (μ : FinDist α) (f : α → V) :
    (step P μ).expect f = μ.expect (fun s ↦ (P s).expect f) :=
  FinDist.expect_finMixture μ P f

/-- Every initial law is stationary for the identity transition. -/
example [DecidableEq α] (μ : FinDist α) (n : ℕ) :
    iterStep FinDist.pure n μ = μ :=
  (stationary_iff_iterStep FinDist.pure μ).mp (FinDist.finMixture_pure_right μ) n

/-- A deterministic flip selects the opposite point mass in one period. -/
private theorem flip_one (b : Bool) :
    iterStep (fun x : Bool ↦ FinDist.pure (!x)) 1 (FinDist.pure b) =
      FinDist.pure (!b) := by
  change iterStep (fun x : Bool ↦ FinDist.pure (!x)) (0 + 1) (FinDist.pure b) = _
  rw [iterStep_succ, iterStep_zero, step_eq_finMixture, FinDist.finMixture_pure_left]

/-- Starting at any point mass, two periods of the flip return to the starting state. -/
example (b : Bool) :
    iterStep (fun x : Bool ↦ FinDist.pure (!x)) 2 (FinDist.pure b) = FinDist.pure b := by
  change iterStep (fun x : Bool ↦ FinDist.pure (!x)) (1 + 1) (FinDist.pure b) = _
  rw [iterStep_add, flip_one, flip_one]
  cases b <;> rfl

/-! ## Alternate employment calibration

State 0 is employed and state 1 unemployed. The separation rate is 1/10 and the job-finding
rate is 1/2. This is the second calibration in #468, not a replacement for #497's regression.
-/

private noncomputable def rows (s : Fin 2) : FinDist (Fin 2) :=
  if s = 0 then
    FinDist.mixture ⟨(9 : ℝ) / 10, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)
  else
    FinDist.mixture ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)

/-- One-step unemployment is separation plus the retained fraction of the current share. -/
private theorem unemployment_step (μ : FinDist (Fin 2)) :
    (step rows μ).pmf 1 = 1 / 10 + (2 / 5) * μ.pmf 1 := by
  have h₀ : (rows 0).pmf 1 = (1 : ℝ) / 10 := by
    rw [rows, ite_eq_left rfl, FinDist.mixture_pmf,
      FinDist.pure_pmf_of_ne (show (0 : Fin 2) ≠ 1 by decide), FinDist.pure_pmf_self]
    norm_num
  have h₁ : (rows 1).pmf 1 = (1 : ℝ) / 2 := by
    rw [rows, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), FinDist.mixture_pmf,
      FinDist.pure_pmf_of_ne (show (0 : Fin 2) ≠ 1 by decide), FinDist.pure_pmf_self]
    norm_num
  rw [step_eq_finMixture, FinDist.finMixture_pmf, Fin.sum_univ_two, h₀, h₁]
  linarith [μ.sum_pmf_two]

/-- Every stationary law for these rows has unemployment exactly one sixth. -/
example (μ : FinDist (Fin 2)) (h : FinDist.finMixture μ rows = μ) :
    μ.pmf 1 = 1 / 6 := by
  have hs := unemployment_step μ
  rw [step_eq_finMixture, h] at hs
  linarith

/-- Exact signed unemployment error at every horizon; no general ergodicity is asserted. -/
example (μ : FinDist (Fin 2)) (n : ℕ) :
    (iterStep rows n μ).pmf 1 - 1 / 6 = (2 / 5 : ℝ) ^ n * (μ.pmf 1 - 1 / 6) := by
  induction n with
  | zero => rw [iterStep_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iterStep_succ, unemployment_step]
    calc
      _ = (2 / 5 : ℝ) * ((iterStep rows n μ).pmf 1 - 1 / 6) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

end MathEconLibTest.MarkovPublicImport
