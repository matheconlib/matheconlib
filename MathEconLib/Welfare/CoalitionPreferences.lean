/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Welfare.Pareto

/-!
# Coalition preferences over outcomes

Each member of a coalition evaluates a whole outcome through her own assignment. Fixing her
preference on assignments gives a preference on outcomes. This lets the two Pareto improvement
relations express gains for the members of a coalition.
-/

@[expose] public section

namespace MathEconLib.Welfare

open Preferences

variable {I O : Type*} {A : I → Type*} (T : Set I)
    (R : (i : I) → Preference (A i)) (assignment : (i : I) → O → A i)

/-- Each member of `T` compares outcomes by comparing the assignments she receives. -/
def coalitionPreferences : T → Preference O :=
  fun i ↦ (R i.val).comap (assignment i.val)

/-- A unanimous strict improvement strictly improves the assignment of each coalition member. -/
theorem unanimousStrictImprovement_coalitionPreferences_iff (x y : O) :
    UnanimousStrictImprovement (coalitionPreferences T R assignment) x y ↔
      ∀ i ∈ T, (R i).lt (assignment i x) (assignment i y) := by
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i.val i.property

/-- A coalition Pareto improvement weakly improves every member's assignment and strictly
improves some member's assignment. -/
theorem paretoImprovement_coalitionPreferences_iff (x y : O) :
    ParetoImprovement (coalitionPreferences T R assignment) x y ↔
      (∀ i ∈ T, (R i).le (assignment i x) (assignment i y)) ∧
        ∃ i ∈ T, (R i).lt (assignment i x) (assignment i y) := by
  unfold ParetoImprovement
  rw [unanimousPreference_le_iff]
  constructor
  · rintro ⟨hweak, i, hstrict⟩
    exact ⟨fun j hj ↦ hweak ⟨j, hj⟩, i.val, i.property, hstrict⟩
  · rintro ⟨hweak, i, hi, hstrict⟩
    exact ⟨fun j ↦ hweak j.val j.property, ⟨i, hi⟩, hstrict⟩

end MathEconLib.Welfare
