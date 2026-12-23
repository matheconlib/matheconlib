/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Stochastic.Basic

/-!
# Private Phase-3 test: Solan–Vieille four-player quitting benchmark

Fork-only certificate test against Scott Hardie's benchmark data
(Solan–Vieille 2002, Figure 2; exact rational data via Hardonian/UNIFORM).
State-dependent actions match the #991/#578 interface shape: alive state has
binary continue/quit actions, absorbed state has a singleton action.
Public history is a list of completed stages; a unilateral deviation replaces
one player's entire behavioral strategy. No upstream claim; #991 note held.
-/

@[expose] public section

namespace MathEconLibExamples.GameTheory.SolanVieillePhase3

/-- Alive (`false`) or absorbed (`true`). -/
abbrev State := Bool

/-- State-dependent actions: binary alive, singleton absorbed. -/
abbrev Action (s : State) := if s then Unit else Bool

/-- Joint action at a state, four players. -/
abbrev JointAction (s : State) := ∀ _ : Fin 4, Action s

/-- Public history: completed stages, most recent first. -/
abbrev History := List (Σ s : State, JointAction s)

/-- Behavioral strategy: history and current state to quit probability. -/
abbrev Strategy (i : Fin 4) := History → (s : State) → ℚ

/-- Profile of behavioral strategies. -/
abbrev Profile := ∀ i : Fin 4, Strategy i

/-- Unilateral deviation replaces the whole strategy (quantifier test). -/
def deviate (σ : Profile) (i : Fin 4) (τ : Strategy i) : Profile :=
  Function.update σ i τ

/-- Deviation to own strategy is identity. -/
theorem deviate_self (σ : Profile) (i : Fin 4) : deviate σ i (σ i) = σ :=
  Function.update_eq_self i σ

/-- Deviation leaves other players untouched. -/
theorem deviate_other (σ : Profile) {i j : Fin 4} (h : j ≠ i) (τ : Strategy i) :
    deviate σ i τ j = σ j :=
  Function.update_of_ne h τ σ

/-- Period-2 witness quit probabilities by history-length parity.
Phase 0: (1/4,0,1/4,0); phase 1: (0,1/4,0,1/4). Absorbed: 0. -/
def witness : Profile := fun i h s =>
  if s then 0
  else if h.length % 2 = 0 then (if i = 0 ∨ i = 2 then 1 / 4 else 0)
  else (if i = 1 ∨ i = 3 then 1 / 4 else 0)

/-- Stage survival in either phase is 9/16. -/
theorem survival_phase : (3 / 4 : ℚ) * 1 * (3 / 4) * 1 = 9 / 16 := by norm_num

/-- Two-stage cycle survival is 81/256. -/
theorem survival_cycle : (9 / 16 : ℚ) * (9 / 16) = 81 / 256 := by norm_num

/-- Cycle absorption is 175/256. -/
theorem absorption_cycle : 1 - (81 / 256 : ℚ) = 175 / 256 := by norm_num

/-- Phase-0 values from benchmark data. -/
def phase0Value : Fin 4 → ℚ := ![181 / 175, 244 / 175, 172 / 175, 228 / 175]

/-- Best pure period-2 deviation values, phase 0. -/
def phase0Deviation : Fin 4 → ℚ := ![39 / 37, 52 / 37, 1, 21 / 16]

/-- Exact maximum pure period-2 regret is 128/6475 raw, attained uniquely at `i = 0`. -/
theorem regret_exact :
    (∀ i, phase0Deviation i - phase0Value i ≤ 128 / 6475) ∧
      ∃ i, phase0Deviation i - phase0Value i = 128 / 6475 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [phase0Value, phase0Deviation]
  · exact ⟨0, by norm_num [phase0Value, phase0Deviation]⟩

/-- Falsifier/boundary control: the bound is attained only at `i = 0`;
in particular player 1's regret is `72/6475 ≠ 128/6475`. -/
theorem regret_unique_maximizer :
    (∀ i, phase0Deviation i - phase0Value i = 128 / 6475 → i = 0) ∧
      phase0Deviation 1 - phase0Value 1 = 72 / 6475 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [phase0Value, phase0Deviation]
  · norm_num [phase0Value, phase0Deviation]

/-- Boundary control: every non-maximizer's regret is at most the
second-largest value `111/6475` (attained at `i = 2`), so the maximizer
is separated by a strict margin, not merely unique. -/
theorem regret_second_le :
    (∀ i, i ≠ 0 → phase0Deviation i - phase0Value i ≤ 111 / 6475) ∧
      phase0Deviation 2 - phase0Value 2 = 111 / 6475 := by
  constructor
  · intro i hi
    fin_cases i <;>
      first
        | exact absurd rfl hi
        | norm_num [phase0Value, phase0Deviation]
  · norm_num [phase0Value, phase0Deviation]

/-- Separation margin between the largest and second-largest regrets. -/
theorem regret_gap : (128 / 6475 : ℚ) - 111 / 6475 = 17 / 6475 := by norm_num

/-- Rescaled regret into [-1,1] is 32/6475. -/
theorem regret_rescaled : (128 / 6475 : ℚ) / 4 = 32 / 6475 := by norm_num

/-- Falsifier: regret is not zero; witness is not exact equilibrium
in the pure period-2 deviation class. -/
theorem regret_pos : (0 : ℚ) < 128 / 6475 := by norm_num

/-- Absorbing payoff bound B = 4 raw. -/
theorem payoff_bound : ∀ v ∈ ([-1, 0, 1, 4] : List ℚ), |v| ≤ 4 := by
  intro v hv
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl <;> norm_num

end MathEconLibExamples.GameTheory.SolanVieillePhase3
