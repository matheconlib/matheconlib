/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite

/-!
# Regression tests for the pure regret table

The zero-sum game with rows (0,2) and (-1,-1) has the Minty sign for every
nonnegative pair of effective scales, not only equal ones. Example from Svyable on #1813.
-/

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibTest.GameTheory.RegretPairing

/-- The public minimizer theorem is usable without assuming nonempty action types. -/
public theorem pure_minimum {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (G : StrategicGame I A ℝ)
    (τ : StrategicGame.FiniteMixedStrategy A) (m r c : I → ℝ) :
    ∃ a, IsLeast (Set.range fun ρ ↦ G.regretPairing ρ τ m r c) (G.pureRegretEntry τ r c a) :=
  G.exists_pure_regretPairing_min τ m r c

private def row (a : Fin 2 → Fin 2) : ℝ :=
  if a 0 = 0 then (if a 1 = 0 then 0 else 2) else -1

private def game : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff i a := if i = 0 then row a else -row a

private theorem zeroSum (a : Fin 2 → Fin 2) : game.payoff 1 a = -game.payoff 0 a := by
  simp [game]

private theorem table (r c : Fin 2 → ℝ) (a : Fin 2 → Fin 2) :
    game.pureRegretEntry (fun _ ↦ FinDist.pure 0) r c a =
      if a 0 = 0 then (if a 1 = 0 then 0 else 2 * (c 1 * r 1))
      else (if a 1 = 0 then c 0 * r 0 else 3 * (c 0 * r 0)) := by
  rw [game.pureRegretEntry_zero_sum zeroSum]
  by_cases h : a 0 = 0 <;> by_cases k : a 1 = 0 <;>
    simp [FinDist.expect_pure, game, row, h, k, Function.update_of_ne] <;> ring

example (m r c : Fin 2 → ℝ) (h : ∀ i, 0 ≤ c i * r i) :
    ∀ σ, 0 ≤ game.regretPairing σ (fun _ ↦ FinDist.pure 0) m r c := by
  rw [game.le_regretPairing_iff]
  intro a
  rw [table]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (h 1)
  · exact h 0
  · exact mul_nonneg (by norm_num) (h 0)

-- In a coordination game, independent mixing can leave the minimizing diagonal.
private def coordination : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff _ a := if a 0 = a 1 then 1 else 0

private noncomputable def fair : StrategicGame.FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2) :=
  fun _ ↦ FinDist.uniform

private theorem diagonal (a : Fin 2 → Fin 2) :
    coordination.pureRegretEntry fair 1 1 a = if a 0 = a 1 then -1 else 1 := by
  have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases cases₂ (a 0) with h | h <;> rcases cases₂ (a 1) with k | k <;>
    norm_num [StrategicGame.pureRegretEntry, FinDist.expect_eq_sum, fair, FinDist.uniform_pmf,
      Fin.sum_univ_two, coordination, Function.update_of_ne, h, k]

example (j : Fin 2) :
    IsLeast (Set.range fun ρ ↦ coordination.regretPairing ρ fair 1 1 1)
      (coordination.regretPairing (fun _ ↦ FinDist.pure j) fair 1 1 1) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [coordination.regretPairing_pure, diagonal, ite_eq_left rfl]
  rintro _ ⟨ρ, rfl⟩
  apply (coordination.le_regretPairing_iff fair 1 1 1 _).mpr _ ρ
  intro a
  rw [diagonal]
  split <;> norm_num

example : coordination.regretPairing fair fair 1 1 1 = 0 := by
  simp [StrategicGame.regretPairing]

example : ¬ IsLeast (Set.range fun ρ ↦ coordination.regretPairing ρ fair 1 1 1)
    (coordination.regretPairing fair fair 1 1 1) := by
  rw [coordination.isLeast_regretPairing_iff]
  intro h
  have bad := h (fun i ↦ i) (by intro i; norm_num [fair, FinDist.uniform_pmf]) (fun _ ↦ 0)
  norm_num [diagonal] at bad

-- Sharing the same random action instead keeps the expected table value at -1.
example : FinDist.uniform.expect (fun j : Fin 2 ↦
    coordination.pureRegretEntry fair 1 1 (fun _ ↦ j)) = -1 := by
  simp only [diagonal, ite_true, FinDist.expect_const]

end MathEconLibTest.GameTheory.RegretPairing
