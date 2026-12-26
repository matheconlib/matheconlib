/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.Arrow
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrafilter aggregation and infinite electorates

An ultrafilter aggregates complete individual preferences into a complete social preference.
The resulting rule satisfies Pareto and IIA on every domain. On an infinite electorate,
the hyperfilter gives a nondictatorial rule on every domain containing all linear profiles,
provided that there are at least two alternatives.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences Filter

universe u v

variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}

/-- Society accepts a weak comparison exactly when its supporters belong to `U`. -/
def ultrafilterRule (U : Ultrafilter N) (D : Set (Profile N fun _ => X)) :
    SocialWelfareFunction D := fun P =>
  { le := fun x y => {i | x ≼[P.1 i] y} ∈ U
    isPreorder :=
      { refl := fun x => Filter.Eventually.of_forall fun i => (P.1 i).le_refl x
        trans := fun x y z hxy hyz =>
          Filter.mem_of_superset (Filter.inter_mem hxy hyz) fun i hi =>
            (P.1 i).le_trans hi.1 hi.2 }
    isTotal := ⟨fun x y => by
      rcases U.mem_or_compl_mem {i | x ≼[P.1 i] y} with h | h
      · exact Or.inl h
      · exact Or.inr (Filter.mem_of_superset h fun i hi =>
          ((P.1 i).total x y).resolve_left hi)⟩ }

@[simp]
theorem ultrafilterRule_le_iff (U : Ultrafilter N) (P : {P // P ∈ D}) (x y : X) :
    x ≼[ultrafilterRule U D P] y ↔ {i | x ≼[P.1 i] y} ∈ U := Iff.rfl

/-- Strict social preference is equivalent to ultrafilter membership of strict supporters. -/
theorem ultrafilterRule_lt_iff (U : Ultrafilter N) (P : {P // P ∈ D}) (x y : X) :
    x ≺[ultrafilterRule U D P] y ↔ {i | x ≺[P.1 i] y} ∈ U := by
  change (_ ∈ U ∧ _ ∉ U) ↔ _ ∈ U
  exact (U.sdiff_mem_iff).symm

/-- Ultrafilter aggregation preserves unanimous strict preferences on every domain. -/
theorem isPareto_ultrafilterRule (U : Ultrafilter N) : IsPareto (ultrafilterRule U D) := by
  intro P x y h
  exact (ultrafilterRule_lt_iff U P y x).2 (Filter.Eventually.of_forall h)

/-- Ultrafilter aggregation satisfies independence of irrelevant alternatives on every domain. -/
theorem isIIA_ultrafilterRule (U : Ultrafilter N) : IsIIA (ultrafilterRule U D) := by
  intro P Q x y h
  simp only [ultrafilterRule_le_iff]
  have heq : {i | y ≼[P.1 i] x} = {i | y ≼[Q.1 i] x} :=
    Set.ext fun i => (h i).1
  rw [heq]

/-- Profiles agreeing on an ultrafilter-large set induce the same social preference. -/
theorem ultrafilterRule_eq_of_eventuallyEq (U : Ultrafilter N)
    (P Q : {P // P ∈ D}) (h : Filter.EventuallyEq (U : Filter N) P.1 Q.1) :
    ultrafilterRule U D P = ultrafilterRule U D Q := by
  apply CompletePreference.ext
  intro x y
  exact Filter.eventually_congr (h.mono fun i hi => by rw [hi])

/-- Changing finitely many voters leaves the hyperfilter social preference unchanged. -/
theorem hyperfilterRule_eq_of_finite_changes [Infinite N] (P Q : {P // P ∈ D})
    (h : {i | P.1 i ≠ Q.1 i}.Finite) :
    ultrafilterRule (Filter.hyperfilter N) D P =
      ultrafilterRule (Filter.hyperfilter N) D Q := by
  apply ultrafilterRule_eq_of_eventuallyEq
  exact Filter.mem_of_superset h.compl_mem_hyperfilter fun i hi => not_not.mp hi

/-- A voter whose singleton is not in the ultrafilter cannot dictate on a domain containing
all linear profiles, as soon as two alternatives are distinct. -/
theorem not_isDictator_ultrafilterRule (U : Ultrafilter N)
    (hD : linearProfiles N X ⊆ D) {x y : X} (hxy : x ≠ y) (i : N)
    (hi : ({i} : Set N) ∉ U) : ¬ IsDictator (ultrafilterRule U D) i := by
  classical
  let r : N → X → ℕ := fun j z =>
    if j = i then (if z = y then 1 else 0) else (if z = x then 1 else 0)
  obtain ⟨P, hP, hr⟩ := exists_mem_linearProfiles_lt_of_lt r
  have hforward : x ≺[P i] y := hr i y x (by simp [r, hxy])
  have hreverse : ∀ j, j ≠ i → y ≺[P j] x := fun j hj =>
    hr j x y (by simp [r, hj, hxy.symm])
  intro hdict
  have hs := (ultrafilterRule_lt_iff U ⟨P, hD hP⟩ x y).1
    (hdict ⟨P, hD hP⟩ x y hforward)
  apply hi
  exact Filter.mem_of_superset hs fun j hj => by
    by_contra hji
    exact (P j).lt_asymm (hreverse j hji) hj

/-- The hyperfilter rule has no dictator on any domain containing all linear profiles. -/
theorem not_isDictatorial_hyperfilterRule [Infinite N] [Nontrivial X]
    (hD : linearProfiles N X ⊆ D) :
    ¬ IsDictatorial (ultrafilterRule (Filter.hyperfilter N) D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  rintro ⟨i, hi⟩
  exact not_isDictator_ultrafilterRule (Filter.hyperfilter N) hD hxy i
    (Set.finite_singleton i).notMem_hyperfilter hi

/-- Fishburn's infinite-electorate counterexample on every domain containing linear profiles. -/
theorem exists_isPareto_isIIA_not_isDictatorial [Infinite N] [Nontrivial X]
    (hD : linearProfiles N X ⊆ D) :
    ∃ F : SocialWelfareFunction D, IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  ⟨ultrafilterRule (Filter.hyperfilter N) D,
    isPareto_ultrafilterRule _, isIIA_ultrafilterRule _,
    not_isDictatorial_hyperfilterRule hD⟩

/-- Fishburn's counterexample on the unrestricted domain of complete profiles. -/
theorem exists_isPareto_isIIA_not_isDictatorial_univ [Infinite N] [Nontrivial X] :
    ∃ F : SocialWelfareFunction (Set.univ : Set (Profile N fun _ => X)),
      IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  exists_isPareto_isIIA_not_isDictatorial (Set.subset_univ _)

/-- Fishburn's counterexample on the domain of all linear profiles. -/
theorem exists_isPareto_isIIA_not_isDictatorial_linearProfiles [Infinite N] [Nontrivial X] :
    ∃ F : SocialWelfareFunction (linearProfiles N X),
      IsPareto F ∧ IsIIA F ∧ ¬ IsDictatorial F :=
  exists_isPareto_isIIA_not_isDictatorial Set.Subset.rfl

end MathEconLib.SocialChoice
