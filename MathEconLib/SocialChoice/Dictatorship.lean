/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

public import MathEconLib.SocialChoice.Basic

/-!
# Dictatorship

A rule with a dictator is Pareto on every domain. On a domain of linear profiles, society's
preference equals the dictator's preference at each profile, and the rule also satisfies IIA.

## Main statements

* `IsDictator.isPareto`: a rule with a dictator satisfies the Pareto property.
* `isDictator_iff_forall_eq`: on linear profiles, dictatorship is equality with one agent's
  preference at every profile.
* `IsDictator.isIIA`: a rule with a dictator on linear profiles satisfies IIA.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v

variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}
  {F : SocialWelfareFunction D} {i : N}

/-- A rule with a dictator satisfies the Pareto property. -/
theorem IsDictator.isPareto (h : IsDictator F i) : IsPareto F :=
  fun P x y hxy => h P y x (hxy i)

/-- At a linear profile, society's preference equals the dictator's preference. -/
theorem IsDictator.eq_of_mem_linearProfiles (h : IsDictator F i) (P : {P // P ∈ D})
    (hP : P.1 ∈ linearProfiles N X) : F P = P.1 i := by
  apply CompletePreference.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    exact ⟨fun _ => (P.1 i).le_refl x, fun _ => (F P).le_refl x⟩
  · rcases lt_or_gt_of_mem_linearProfiles hP hxy i with hyx | hxy'
    · exact ⟨fun hs => ((h P y x hyx).2 hs).elim, fun hi => (hyx.2 hi).elim⟩
    · exact ⟨fun _ => hxy'.1, fun _ => (h P x y hxy').1⟩

/-- On a domain of linear profiles, a dictator's preference determines society's preference. -/
theorem isDictator_iff_forall_eq (hD : D ⊆ linearProfiles N X) :
    IsDictator F i ↔ ∀ P : {P // P ∈ D}, F P = P.1 i := by
  refine ⟨fun h P => h.eq_of_mem_linearProfiles P (hD P.2), ?_⟩
  intro h P x y hxy
  rw [h P]
  exact hxy

/-- A rule with a dictator on linear profiles is independent of irrelevant alternatives. -/
theorem IsDictator.isIIA (h : IsDictator F i) (hD : D ⊆ linearProfiles N X) : IsIIA F := by
  intro P Q x y hxy
  rw [h.eq_of_mem_linearProfiles P (hD P.2), h.eq_of_mem_linearProfiles Q (hD Q.2)]
  exact (hxy i).1

end MathEconLib.SocialChoice
