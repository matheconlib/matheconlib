/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoavWage
import Mathlib.Tactic.NormNum

/-!
# Concrete Galor–Moav wage clearing and selection checks

These checks instantiate the clearing and fertility APIs with exact numbers.
Schooling policies are specified inputs; household optimality, calibration, and
an equilibrium transition between the two income comparisons are not asserted.

## References

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, Quarterly Journal of Economics 117(4), 1133–1191, equations (8), (14)–(22).
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

set_option linter.privateModule false

noncomputable section
open MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav

namespace MathEconLibTest.Macroeconomics.GalorMoav

private def economy : Model where
  γ := 1 / 2
  c := 1
  δ := 1 / 10
  α := 1 / 2
  X := 1
  eA := fun _ => 1 / 10
  eB := fun _ => 0
  h := fun e _ => 1 + e
  φ := fun e => e

private def state : State := ⟨4, 1, 1 / 2, 1 / 10, 2⟩

/-- A nondegenerate bracket yields a viable clearing wage, unique among all
positive clearing wages for this fixed technology, population, and composition. -/
example : ∃ w ∈ Set.Icc (2 : ℝ) 4,
    economy.Clears (Model.atWage state w) ∧
    economy.Viable (Model.atWage state w) ∧
    ∀ v : ℝ, 0 < v → economy.Clears (Model.atWage state v) → v = w := by
  have hbracket : economy.wageLoad state 2 ≤ state.A * economy.X ∧
      state.A * economy.X ≤ economy.wageLoad state 4 := by
    norm_num [Model.wageLoad, typeLoad, mean, economy, state,
      Model.humanA, Model.humanB, Real.rpow_two]
  obtain ⟨w, hw, hc, ha, hb⟩ := economy.viable_clearing_wage_exists state
    (lo := 2) (hi := 4)
    (by norm_num [economy]) (by norm_num [economy]) (by norm_num [economy])
    (by norm_num [state]) (by norm_num [state]) (by norm_num [state])
    (by norm_num [economy, Model.humanA]) (by norm_num [economy, Model.humanB])
    (by norm_num [economy, state]) (by norm_num) (by norm_num) hbracket
    (by norm_num [economy, Model.humanA]) (by norm_num [economy, Model.humanB])
  refine ⟨w, hw, hc, ?_, ?_⟩
  · exact ⟨by norm_num [economy], by norm_num [economy], ha, hb,
      by norm_num [economy], by norm_num [economy]⟩
  · intro v hv hcv
    exact economy.clearing_wage_unique state
      (by norm_num [economy]) (by norm_num [economy]) (by norm_num [economy])
      (by norm_num [economy]) (by norm_num [state]) (by norm_num [state])
      (by norm_num [state]) (by norm_num [economy, Model.humanA])
      (by norm_num [economy, Model.humanB]) (by norm_num [economy, state])
      hv (lt_of_lt_of_le (by norm_num) hw.1) hcv hc

/-- With fixed schooling costs, doubling both potential incomes reverses the
selection direction: initially both subsistence constraints bind; afterward
both child-time budgets saturate. -/
example :
    (1 / 2 : ℝ) < nextShare (1 / 2)
      (fertility (1 / 2) 1 (1 / 10) (3 / 2) (1 / 10))
      (fertility (1 / 2) 1 (1 / 10) (11 / 10) 0) ∧
    nextShare (1 / 2)
      (fertility (1 / 2) 1 (1 / 10) 3 (1 / 10))
      (fertility (1 / 2) 1 (1 / 10) (11 / 5) 0) < (1 / 2 : ℝ) := by
  constructor
  · apply (selection_increases_iff (by norm_num) (by norm_num)
      (by norm_num [mean, fertility, childTime])).mpr
    exact constrained_fertility_advantage
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · apply (selection_decreases_iff (by norm_num) (by norm_num)
      (by norm_num [mean, fertility, childTime])).mpr
    exact wealthy_fertility_reversal
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathEconLibTest.Macroeconomics.GalorMoav

end
