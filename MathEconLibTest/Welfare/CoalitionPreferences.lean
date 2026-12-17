/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Welfare

/-!
# Coalition improvements from assignment preferences

One member's assignment stays fixed and another member strictly gains. The example establishes
a Pareto improvement and rules out unanimous strict improvement.
-/

namespace MathEconLibTest.Welfare.CoalitionPreferences

open MathEconLib.Preferences MathEconLib.Welfare

/-- The first member has one assignment and the second has natural-number assignments. -/
private def Assignment : Bool → Type
  | false => Fin 1
  | true => ℕ

private def preference : (i : Bool) → Preference (Assignment i)
  | false => Preference.ofPreorder (inferInstanceAs (Preorder (Fin 1)))
  | true => Preference.ofPreorder (inferInstanceAs (Preorder ℕ))

private def assignment : (i : Bool) → Bool → Assignment i
  | false, _ => (0 : Fin 1)
  | true, false => (0 : ℕ)
  | true, true => (1 : ℕ)

example : ParetoImprovement (coalitionPreferences Set.univ preference assignment) false true := by
  apply (paretoImprovement_coalitionPreferences_iff Set.univ preference assignment false true).2
  refine ⟨?_, true, trivial, ?_⟩
  · intro i _
    cases i
    · exact (preference false).le_refl _
    · change (0 : ℕ) ≤ 1
      decide
  · change (0 : ℕ) ≤ 1 ∧ ¬ (1 : ℕ) ≤ 0
    decide

example :
    ¬ UnanimousStrictImprovement (coalitionPreferences Set.univ preference assignment)
      false true := by
  intro h
  have hall := (unanimousStrictImprovement_coalitionPreferences_iff Set.univ preference
    assignment false true).1 h
  exact (preference false).lt_irrefl _ (hall false trivial)

end MathEconLibTest.Welfare.CoalitionPreferences
