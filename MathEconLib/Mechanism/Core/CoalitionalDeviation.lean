/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Core.Profile
public import Mathlib.Data.Set.Insert

/-!
# Admissible coalitional deviations

A coalition can replace its reports while fixing the reports of agents outside it. Both profiles
must belong to the report domain, which may constrain different agents' reports jointly. Members
of the coalition may retain their reports.
-/

@[expose] public section

namespace MathEconLib.Mechanism

variable {I : Type*} {R : I → Type*}

/-- Both profiles are admissible, and only members of `T` may change their reports. -/
def IsCoalitionalDeviationOn (D : Set (Profile R)) (T : Set I) (P P' : Profile R) : Prop :=
  P ∈ D ∧ P' ∈ D ∧ ∀ i ∉ T, P' i = P i

/-- A deviation by a singleton is exactly a single update with both profiles in the domain. -/
theorem isCoalitionalDeviationOn_singleton_iff [DecidableEq I]
    {D : Set (Profile R)} {i : I} {P P' : Profile R} :
    IsCoalitionalDeviationOn D {i} P P' ↔
      P ∈ D ∧ P' ∈ D ∧ P' = Function.update P i (P' i) := by
  simp only [IsCoalitionalDeviationOn, Function.eq_update_iff, Set.mem_singleton_iff,
    eq_self, true_and]

end MathEconLib.Mechanism
