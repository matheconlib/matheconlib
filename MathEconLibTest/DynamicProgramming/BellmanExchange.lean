/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! The discounted error multiplier is attained by a persistent payoff difference. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

namespace BellmanExchangeTest

private noncomputable def persistent (ε : ℝ) : Model Bool Unit where
  menu _ := {()}
  available _ := Finset.singleton_nonempty _
  reward s _ := if s then ε else 0
  row s _ := (FinDist.pure ()).map (fun _ ↦ s)

private def compares (x y u v : Bool) := x = true ∧ y = false ∧ u = false ∧ v = false

private theorem matched (ε : ℝ) : Exchange (persistent ε) compares Unit ε := by
  rintro _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩ a _ b _
  refine ⟨(), Finset.mem_singleton_self _, (), Finset.mem_singleton_self _, ?_,
    FinDist.pure (), fun _ ↦ true, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false,
    rfl, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  simp [persistent]

example (ε : ℝ) (β : ℝ≥0) (hβ : β < 1) :
    let V := valueFunction (persistent ε) β hβ
    V true + V false = V false + V false + ε / (1 - (β : ℝ)) := by
  intro V
  have eqn (s : Bool) : V s = (if s then ε else 0) + (β : ℝ) * V s := by
    obtain ⟨a, _, ha⟩ := attained (persistent ε) β V s
    rw [show bellman (persistent ε) β V = V from fixed _ _ hβ] at ha
    simpa [score, persistent, FinDist.expect_map, FinDist.expect_pure] using ha
  apply le_antisymm ((matched ε).discounted β hβ ⟨rfl, rfl, rfl, rfl⟩)
  have ht := eqn true
  have hf := eqn false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have hl : ε / (1 - (β : ℝ)) ≤ V true - V false := by
    apply (div_le_iff₀ hp).mpr
    linarith
  linarith

end BellmanExchangeTest
