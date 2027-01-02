/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Optimization.Marginal
import Mathlib.Tactic.NormNum

/-! # A shared two-unit budget and a failure without diminishing returns -/

open MathEconLib MathEconLib.Preferences MathEconLib.Optimization.Edmonds.Marginal
namespace MathEconLibTest.Marginal

private def budget (s : Finset Bool) : ℕ := if s = ∅ then 0 else 2

private noncomputable def payoff (i : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if i then 5 else 4

private theorem diminishing (i : Bool) : Antitone (gain payoff i) := by
  intro a b h
  by_cases ha : a = 0
  · cases i <;> by_cases hb : b = 0 <;> norm_num [gain, payoff, ha, hb]
  · have hb : b ≠ 0 := by omega
    simp [gain, payoff, ha, hb]

-- The first five-dollar unit beats four, but its successor is worth zero.
example : inc (inc 0 true) false ∈
    Choice.maximizers (Preference.ofUtility (welfare payoff)) (feasible budget) := by
  have hs : ∀ a b, budget (a ∪ b) + budget (a ∩ b) ≤ budget a + budget b := by decide
  apply Run.optimal hs diminishing
  apply Run.step (i := true)
  · refine ⟨?_, by norm_num [gain, payoff], fun j _ => ?_⟩
    · unfold feasible
      change ∀ s : Finset Bool, ∑ k ∈ s, inc 0 true k ≤ budget s
      decide
    · cases j <;> norm_num [gain, payoff]
  apply Run.step (i := false)
  · refine ⟨?_, by norm_num [gain, payoff, inc], fun j _ => ?_⟩
    · change ∀ s : Finset Bool, ∑ k ∈ s, inc (inc 0 true) false k ≤ budget s
      decide
    · cases j <;> norm_num [gain, payoff, inc]
  apply Run.stop
  intro j _
  cases j <;> norm_num [gain, payoff, inc]

private noncomputable def threshold (_ : Bool) (k : ℕ) : ℝ := if k < 2 then 0 else 1

-- Greedy can stop at zero although buying two units together is profitable.
example : Run budget threshold 0 0 ∧
    (0 : Bool → ℕ) ∉ Choice.maximizers (Preference.ofUtility (welfare threshold))
      (feasible budget) := by
  refine ⟨.stop (by intro i _; norm_num [gain, threshold]), ?_⟩
  rw [Choice.mem_maximizers_ofUtility]
  intro h
  have hy : inc (inc 0 true) true ∈ feasible budget := by
    change ∀ s : Finset Bool, ∑ k ∈ s, inc (inc 0 true) true k ≤ budget s
    decide
  have hw : welfare threshold (inc (inc 0 true) true) ≤ welfare threshold 0 := h.2 hy
  rw [welfare_inc, welfare_inc] at hw
  norm_num [gain, threshold, inc] at hw

end MathEconLibTest.Marginal
