/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A concrete client of the Galor–Weil family API

Constant human capital gives a verified corner education choice for the
household block of Galor and Weil (2000), equations (4)–(10). The example
constructs admissible primitives and proves the education and quantity claims
through the public API, with no population or growth assumptions. Constant human
capital exercises the general ratio formulation. It lies outside the
strict-concavity results in `School`. Exact signature pins cover both separation
equivalences.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

-- This client exposes no additional example API.
set_option linter.privateModule false

open MathEconLib.Examples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.GalorWeil.FamilyClient

/-- The bridge and its feasibility consequences keep preference weights unrestricted. -/
example (γ cMin z τq τe n e : ℝ) :
    Parent.HouseholdFeasible z cMin τq τe n e ↔
      0 ≤ e ∧ (Parent.quantityProblem γ cMin τq τe e).Feasible z n :=
  Parent.feasible_at_education γ cMin z τq τe n e

example {z cMin τq τe n e : ℝ} (hz : 0 < z)
    (hf : Parent.HouseholdFeasible z cMin τq τe n e) :
    n * Parent.childCost τq τe e ≤ 1 - cMin / z :=
  Parent.feasible_time_le hz hf

example {cMin τq τe n e : ℝ} (hc : 0 < cMin) (hq : 0 < τq) (he : 0 ≤ τe)
    (hf : Parent.HouseholdFeasible cMin cMin τq τe n e) : n = 0 :=
  Parent.boundary_fertility_zero hc hq he hf

example {z cMin τq τe n e : ℝ} (hz0 : 0 < z) (hz : z < cMin)
    (hq : 0 < τq) (he : 0 ≤ τe) : ¬ Parent.HouseholdFeasible z cMin τq τe n e :=
  Parent.infeasible_below_subsistence hz0 hz hq he

noncomputable def household : Family := ⟨1 / 2, 1, 1, 1⟩

def humanCapital (_ : ℝ) : ℝ := 1

theorem admissible : household.Admissible := by
  norm_num [Family.Admissible, household]

/-- The global tangent is exact and the education FOC is strictly negative at zero. -/
theorem education_demand : household.EducationDemand humanCapital 0 := by
  apply Family.educationDemand_of_foc admissible (d := 0) (by norm_num)
  · intro e _
    simp [humanCapital]
  · norm_num [Parent.EducationFOC, Parent.childCost, household, humanCapital]

/-- All viable incomes and all positive external wages share zero education. -/
theorem choice {z w : ℝ} (hz : 1 < z) (hw : 0 < w) :
    household.IsChoice z w humanCapital (household.fertility z 0) 0 := by
  exact (Family.choice_iff admissible hz hw
    (by intro e _; norm_num [humanCapital])).mpr ⟨education_demand, rfl⟩

theorem low_income_quantity : household.fertility (3 / 2) 0 = 1 / 3 := by
  norm_num [Family.fertility, household, Parent.fertility,
    Parent.childTime, Parent.childCost]

theorem high_income_quantity : household.fertility 3 0 = 1 / 2 := by
  norm_num [Family.fertility, household, Parent.fertility,
    Parent.childTime, Parent.childCost]

/-- A fully discharged client: same primitives and human capital, arbitrary positive
wage, two incomes, and exact globally optimal quantity/quality pairs. -/
theorem two_income_choices {w : ℝ} (hw : 0 < w) :
    household.IsChoice (3 / 2) w humanCapital (1 / 3) 0 ∧
    household.IsChoice 3 w humanCapital (1 / 2) 0 ∧
    household.fertility (3 / 2) 0 < household.fertility 3 0 := by
  constructor
  · rw [← low_income_quantity]
    exact choice (by norm_num) hw
  constructor
  · rw [← high_income_quantity]
    exact choice (by norm_num) hw
  · rw [low_income_quantity, high_income_quantity]
    norm_num

/-- Further income growth beyond the threshold does not raise fertility. -/
theorem saturated_quantity {z : ℝ} (hz : 2 ≤ z) :
    household.fertility z 0 = 1 / 2 := by
  have hz0 : 0 < z := by linarith
  have hdiv : (1 : ℝ) / z ≤ 1 / 2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz
  have hcap : household.γ ≤ 1 - household.c / z := by
    dsimp [household]
    linarith
  rw [Family.fertility_of_unconstrained hcap]
  norm_num [household, Parent.childCost]

/-- Pin the family choice characterization with its exact assumptions. -/
example {F : Family} (hF : F.Admissible) {z w n e : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w)
    (hh : ∀ e, 0 ≤ e → 0 < h e) :
    F.IsChoice z w h n e ↔ F.EducationDemand h e ∧ n = F.fertility z e :=
  Family.choice_iff hF hz hw hh

/-- Pin the equivalence with separate education and conditional fertility choices. -/
example {F : Family} (hF : F.Admissible) {z w n e : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w)
    (hh : ∀ a, 0 ≤ a → 0 < h a) :
    F.IsChoice z w h n e ↔ F.EducationDemand h e ∧
      (F.childProblem e).IsChoice z (w * h e) n :=
  Family.separate_choices_iff hF hz hw hh

end MathEconLibTest.Macroeconomics.GalorWeil.FamilyClient
