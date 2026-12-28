/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedStudy
import Mathlib.Tactic.NormNum

/-!
# One study, two competing sites

Each report has probability one half. At most one project may be funded under
the restricted menu. The standalone sum can err in either direction.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.SharedStudy

open MathEconLib.Probability MathEconLib.Optimization.SharedStudy

-- A budget for at most one project, including the option to build neither.
private def menu : Finset (Finset Bool) := {{true}, {false}, ∅}
private theorem feasible : menu.Nonempty := by unfold menu; simp

private theorem one (c z : Bool → ℝ) :
    best c feasible z = max (z true - c true) (max (z false - c false) 0) := by
  unfold best menu
  rw [Finset.sup'_insert (by simp), Finset.sup'_insert (by simp), Finset.sup'_singleton]
  simp only [Finset.sum_singleton, Finset.sum_empty]

/-- Both sites are profitable. The report tells which site is better. -/
def ranking (t i : Bool) : ℝ := if i = t then 4 else 2

/-- Both sites are profitable or both lose money. -/
def common (t _i : Bool) : ℝ := if t then 4 else 0

example : fee FinDist.uniform ranking (fun _ ↦ 1) feasible = 1 ∧
    fee FinDist.uniform ranking (fun _ ↦ 1) Finset.univ_nonempty = 0 := by
  rw [fee_univ]
  simp only [fee, one, prior, MathEconLib.Optimization.OutageStudy.fee,
    FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf, smul_eq_mul]
  norm_num [ranking, Fintype.card_bool]

example : fee FinDist.uniform common (fun _ ↦ 2) feasible = 1 ∧
    fee FinDist.uniform common (fun _ ↦ 2) Finset.univ_nonempty = 2 := by
  rw [fee_univ]
  simp only [fee, one, prior, MathEconLib.Optimization.OutageStudy.fee,
    FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf, smul_eq_mul]
  norm_num [common, Fintype.card_bool]

end MathEconLibTest.SharedStudy
