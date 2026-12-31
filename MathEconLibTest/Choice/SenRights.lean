/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.SenRights
import Mathlib.Tactic

/-!
# Fixed-profile rights and Pareto regressions

The orientation of strict preferences and every maximal feasible subset are pinned.
-/

@[expose] public section

namespace MathEconLibTest.SenRights

open MathEconLib.Preferences MathEconLibExamples.Choice.SenRights

/-- Independently pin the linear individual rankings, with larger utility preferred. -/
theorem individual_rankings :
    (profile 0).toPreference.lt 2 0 ∧ (profile 0).toPreference.lt 0 1 ∧
    (profile 0).toPreference.lt 2 1 ∧ (profile 1).toPreference.lt 1 2 ∧
    (profile 1).toPreference.lt 2 0 ∧ (profile 1).toPreference.lt 1 0 := by
  norm_num [profile_lt_iff, utility]

/-- The impossibility is not a consequence of requiring a complete social ranking. -/
theorem even_incomplete_impossible :
    ¬ ∃ R : Preference (Fin 3),
      StrictPareto profile R ∧ PairRight profile R 0 0 1 ∧ PairRight profile R 1 1 2 := by
  rintro ⟨R, h⟩
  exact incompatible R h

/-- All maximal proper subsets have complete witnesses, with the omitted obligation false. -/
theorem three_exact_witnesses :
    (∃ R : CompletePreference (Fin 3), ¬ StrictPareto profile R.toPreference ∧
      PairRight profile R.toPreference 0 0 1 ∧ PairRight profile R.toPreference 1 1 2) ∧
    (∃ R : CompletePreference (Fin 3), StrictPareto profile R.toPreference ∧
      ¬ PairRight profile R.toPreference 0 0 1 ∧ PairRight profile R.toPreference 1 1 2) ∧
    (∃ R : CompletePreference (Fin 3), StrictPareto profile R.toPreference ∧
      PairRight profile R.toPreference 0 0 1 ∧ ¬ PairRight profile R.toPreference 1 1 2) :=
  ⟨⟨increasing, drop_pareto⟩, ⟨profile 1, drop_zero_right⟩, ⟨profile 0, drop_one_right⟩⟩

/-- The full bundle is excluded even under the exact selected-requirements interface. -/
theorem all_selected_impossible :
    ¬ ∃ R : CompletePreference (Fin 3),
      (∀ x y, x ≠ y → R.toPreference.lt x y ∨ R.toPreference.lt y x) ∧
      (True → StrictPareto profile R.toPreference) ∧
      (True → PairRight profile R.toPreference 0 0 1) ∧
      (True → PairRight profile R.toPreference 1 1 2) := by
  intro h
  exact (selected_requirements_iff True True True).mp h ⟨trivial, trivial, trivial⟩

end MathEconLibTest.SenRights
