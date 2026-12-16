/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Externalities.SupportingPrice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A supporting price with weighted contributions

Two firms emit `x ≥ 0`, firm `0` with weight `1` and firm `1` with weight `2` in the aggregate (one
unit of firm `1`'s emission does twice the harm), and the damage is linear, `D z = z`. Firm `0` has
benefit `2x - x² / 2`, firm `1` has benefit `3x - x² / 2`. Under the price `p = id` firm `0` pays
`x` and firm `1` pays `2x`; both emit `1`, and the supporting-price theorem shows that this profile
maximizes welfare. The scalar API does not directly parameterize these weights; with positive
weights the example could also be written in rescaled emission coordinates. The general setup
makes the contribution maps explicit.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Externalities.SupportingPrice

open Set MathEconLib.Externalities.SupportingPrice

/-- Two firms with weighted contributions to a linear damage. -/
def weightedProblem : Problem (Fin 2) (fun _ ↦ ℝ) ℝ where
  feasible _ := Ici 0
  benefit i x := if i = 0 then 2 * x - x ^ 2 / 2 else 3 * x - x ^ 2 / 2
  contribution i x := if i = 0 then x else 2 * x
  damage z := z

theorem weightedProblem_isPriceResponse :
    weightedProblem.IsPriceResponse LinearMap.id (fun _ ↦ 1) := by
  refine Problem.isPriceResponse_iff.2 fun i ↦ ?_
  fin_cases i <;>
    exact ⟨by norm_num [weightedProblem], fun x _ ↦ by
      simp [weightedProblem]; nlinarith [sq_nonneg (x - 1)]⟩

/-- Both firms emitting `1` maximizes welfare. -/
theorem weightedProblem_mem_welfareMaximizers :
    (fun _ ↦ (1 : ℝ)) ∈ weightedProblem.welfareMaximizers :=
  Problem.mem_welfareMaximizers_of_isPriceResponse (S := univ) weightedProblem_isPriceResponse
    (fun _ _ ↦ trivial) fun _ _ ↦ by simp [weightedProblem]

end MathEconLibExamples.Externalities.SupportingPrice
