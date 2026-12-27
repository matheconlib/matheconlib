/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Optimization.Edmonds
import Mathlib.Tactic.NormNum

/-! # Two users of one shared resource -/

open Finset MathEconLib MathEconLib.Preferences MathEconLib.Optimization.Edmonds
namespace MathEconLibTest.Edmonds

/-- A shared unit worth three and a private unit worth two for participant zero. -/
private noncomputable def capacity (s : Finset (Fin 2)) : ℝ :=
  (if 0 ∈ s ∨ 1 ∈ s then 3 else 0) + if 0 ∈ s then 2 else 0

private theorem submod (a b : Finset (Fin 2)) :
    capacity (a ∪ b) + capacity (a ∩ b) ≤ capacity a + capacity b := by
  by_cases ha : 0 ∈ a <;> by_cases hb : 0 ∈ b <;>
    by_cases hc : 1 ∈ a <;> by_cases hd : 1 ∈ b <;> norm_num [capacity, ha, hb, hc, hd]

example (w : Fin 2 → ℝ) :
    greedy capacity (order w) ∈
      Choice.maximizers (Preference.ofUtility (value w)) (base capacity) :=
  (optimal capacity (order w) w (by simp [capacity]) submod (sorted w)).1

example (w : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ w i) :
    greedy capacity (order w) ∈
      Choice.maximizers (Preference.ofUtility (value w)) (polymatroid capacity) := by
  apply polymatroid_optimal capacity _ w (by simp [capacity]) submod _ (sorted w) hp
  intro a b hab
  unfold capacity
  have h₀ : 0 ∈ a → 0 ∈ b := fun h => hab h
  have h₁ : 1 ∈ a → 1 ∈ b := fun h => hab h
  split_ifs <;> norm_num <;> tauto

-- Paying each user their standalone entitlement would require eight units, but only five exist.
example : (fun i => capacity {i}) ∉ base capacity := by
  intro h
  have ht := h.2
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide] at ht
  norm_num [capacity] at ht

private noncomputable def complementarity (s : Finset (Fin 2)) : ℝ :=
  if 0 ∈ s ∧ 1 ∈ s then 1 else 0

example : ¬ ∀ a b, complementarity (a ∪ b) + complementarity (a ∩ b) ≤
    complementarity a + complementarity b := by
  intro h
  have ht := h {0} {1}
  norm_num [complementarity] at ht

example : greedy complementarity (Equiv.refl _) ∉ base complementarity := by
  intro h
  have ht := h.1 {1}
  norm_num [greedy, initial, complementarity] at ht

end MathEconLibTest.Edmonds
