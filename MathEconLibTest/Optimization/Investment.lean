/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Investment decisions on the saturated frontier min(4t, 8). -/

set_option linter.privateModule false

open MathEconLib.Optimization.Investment MathEconLib.Optimization.PriceFrontier

namespace InvestmentTest

private noncomputable def menu : Finset (ℝ × ℝ) := {(0, 4), (8, 0)}

private theorem hn : menu.Nonempty := ⟨(0, 4), by simp [menu]⟩

-- A corner with no active rate equal to marginal cost.
example : Optimal hn 2 0 5 2 := by
  apply (optimal_iff le_rfl).mpr
  refine ⟨by norm_num, by norm_num, (0, 4), (8, 0), ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Active, menu, bill]

-- The same project under a binding financing limit.
example : Optimal hn 2 0 1 1 := by
  apply (optimal_iff le_rfl).mpr
  refine ⟨by norm_num, le_rfl, (0, 4), (0, 4), ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Active, menu, bill]

-- Rising marginal cost selects a unique amount inside the first regime.
example (s : ℝ) : Optimal hn 2 1 5 s ↔ s = 1 := by
  have h : Optimal hn 2 1 5 1 := by
    apply (optimal_iff zero_le_one).mpr
    refine ⟨by norm_num, by norm_num, (0, 4), (0, 4), ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Active, menu, bill]
  exact ⟨fun hs ↦ h.unique hs zero_lt_one, fun e ↦ e.symm ▸ h⟩

-- No expenditure is justified at a unit cost of five.
example : Optimal hn 5 0 5 0 := by
  apply (optimal_iff le_rfl).mpr
  refine ⟨le_rfl, by norm_num, (0, 4), (0, 4), ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Active, menu, bill]

-- At a unit cost of four the full initial segment ties.
example (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 2) : Optimal hn 4 0 5 s := by
  have h₀ : Optimal hn 4 0 5 0 := by
    apply (optimal_iff le_rfl).mpr
    refine ⟨le_rfl, by norm_num, (0, 4), (0, 4), ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Active, menu, bill]
  have h₂ : Optimal hn 4 0 5 2 := by
    apply (optimal_iff le_rfl).mpr
    refine ⟨by norm_num, by norm_num, (0, 4), (8, 0), ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Active, menu, bill]
  exact h₀.between h₂ hs ht

end InvestmentTest

section

variable {L : Finset (ℝ × ℝ)} {hL : L.Nonempty} {k g B t : ℝ}

example (hg : 0 ≤ g) : Optimal hL k g B t ↔ Certified L k g B t :=
  optimal_iff hg

example (hg : 0 ≤ g) (ht : t ∈ candidates L k g B) :
    Optimal hL k g B t ↔ ∀ s ∈ candidates L k g B, net hL k g s ≤ net hL k g t :=
  candidate_iff hg ht

example (hc : Certified L k g B t) (s : ℝ) (hs : 0 ≤ s) (hb : s ≤ B) :
    g * (s - t) ^ 2 ≤ net hL k g t - net hL k g s :=
  hc.loss hL hs hb

example (h : L.Nonempty) (hg : 0 ≤ g) : Optimal h k g 0 0 := by
  obtain ⟨a, ha, hm⟩ := L.exists_min_image (fun i ↦ bill i 0) h
  exact (optimal_iff hg).mpr ⟨le_rfl, le_rfl, a, a, ⟨ha, hm⟩, ⟨ha, hm⟩,
    fun hlt ↦ (lt_irrefl _ hlt).elim, fun hlt ↦ (lt_irrefl _ hlt).elim⟩

end
