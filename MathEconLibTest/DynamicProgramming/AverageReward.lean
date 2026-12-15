/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Average reward at the certification threshold

Both states offer two actions. Taking the unit bonus resets the state to false.
Forgoing the bonus draws a fair coin. The high state pays one extra unit.
At the zero starting bias the residual span is one, the row distance is one half,
and the observed bonus meets the action threshold exactly.
-/

@[expose] public section

namespace MathEconLibTest.DynamicProgramming.AverageReward

open MathEconLib.Probability MathEconLib.DynamicProgramming.AverageReward

def menu (_ : Bool) : Finset Bool := Finset.univ

noncomputable def rows (_ a : Bool) : FinDist Bool :=
  if a then FinDist.pure false else
    FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure false) (FinDist.pure true)

def reward (i a : Bool) : ℝ := (if i then 1 else 0) + (if a then 1 else 0)

private theorem mixing (i j a b : Bool) (_ : a ∈ menu i) (_ : b ∈ menu j) :
    rowTV (rows i a) (rows j b) ≤ 1 / 2 := by
  cases a <;> cases b <;>
    norm_num [rowTV, rows, Fintype.sum_bool, FinDist.pure_pmf, FinDist.mixture_pmf,
      -FinDist.pmf_eq_coe]

theorem bonus_certified (s : Bool) :
    (∃ w g, w s = 0 ∧ IsSolution menu rows reward w g) ∧
      ∀ w g, IsSolution menu rows reward w g →
        w s + g = reward s true + (rows s true).expect w := by
  refine exists_and_certify menu rows reward (fun _ ↦ ⟨true, Finset.mem_univ _⟩)
    (κ := 1 / 2) (by norm_num) mixing (fun _ ↦ 0) (fun i ↦ reward i true)
    reward (δ := 1) (ε := 0) ?_ ?_ ?_ s (a := true) (Finset.mem_univ true) ?_
  · intro i
    refine ⟨⟨true, Finset.mem_univ _, rfl⟩, ?_⟩
    intro a _
    cases i <;> cases a <;> norm_num [reward]
  · intro i j
    cases i <;> cases j <;> norm_num [reward]
  · intro i j a b _ _
    simp only [FinDist.expect_const, add_zero, sub_self, le_refl]
  · intro b _ hb
    cases b
    · cases s <;> norm_num [rowTV, rows, Fintype.sum_bool, FinDist.pure_pmf,
        FinDist.mixture_pmf, reward, -FinDist.pmf_eq_coe]
    · exact (hb rfl).elim

example (w v : Bool → ℝ) (g t : ℝ) (hw : IsSolution menu rows reward w g) :
    IsSolution menu rows reward v t ↔ t = g ∧ ∃ c : ℝ, ∀ i, v i = c + w i :=
  solution_iff_shift menu rows reward false (κ := 1 / 2) (by norm_num) mixing hw v t

end MathEconLibTest.DynamicProgramming.AverageReward
