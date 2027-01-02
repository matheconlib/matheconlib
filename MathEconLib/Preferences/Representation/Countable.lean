/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/

module

public import MathEconLib.Preferences.Representation.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Order.CountableDenseLinearOrder

/-!
# Real utility representation on countable domains

A complete preference over a countable type of alternatives admits a real-valued ordinal
utility representation. Weak preference agrees with weak inequality of utility, so indifferent
alternatives receive the same utility.

## References

Ritinkar Das Bhaumik, EcoLean,
[`exists_utility_of_encodable_complete_transitive`](https://github.com/RitinkarDB/eco-lean/blob/1cbfff6337f34c45e66d70cde2fd5d98dcc43911/EcoLean/ChoicePreferenceUtility/Utility.lean#L841-L854),
motivates this result (R2 of [roadmap #2144](https://github.com/matheconlib/matheconlib/issues/2144)).
The proof embeds the countable linear order of indifference classes into the reals using Mathlib.
-/

@[expose] public section

namespace MathEconLib.Preferences.CompletePreference

/-- Every complete preference on a countable type is represented by a real-valued utility. -/
theorem exists_isRepresentedBy_real_of_countable {X : Type*} [Countable X]
    (R : CompletePreference X) : ∃ u : X → ℝ, R.IsRepresentedBy u := by
  classical
  let : Preorder X := R.toPreference.toPreorder
  let : Std.Total ((· ≤ ·) : X → X → Prop) := R.isTotal
  let : Countable (Antisymmetrization X (· ≤ ·)) := Quotient.countable
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (Antisymmetrization X (· ≤ ·)) ℝ
  refine ⟨fun x ↦ e (toAntisymmetrization (· ≤ ·) x), fun x y ↦ ?_⟩
  exact toAntisymmetrization_le_toAntisymmetrization_iff.symm.trans e.le_iff_le.symm

end MathEconLib.Preferences.CompletePreference

end
