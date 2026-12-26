/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

/-!
# Revealed preference with common exclusions

A buyer faces advertised menus but some suppliers may be inaccessible throughout the
sample. Fix a utility ranking. A supplier strictly preferred to a purchase in any menu
must be excluded, yet no supplier ever purchased can be excluded. This gives both the
least rationalizing restriction and a two-observation test for its existence.

Coercion is one motivation for missing alternatives (issue #1267). These observations
alone do not distinguish coercion from other barriers to access.
-/

@[expose] public section

namespace MathEconLib.RevealedPreference

open Choice Preferences

variable {T A V : Type*} [LinearOrder V] (u : A → V) (menu : T → Set A) (x : T → A)

/-- Advertised alternatives strictly preferred to the purchase on at least one occasion. -/
def requiredExclusions : Set A := {y | ∃ t, y ∈ menu t ∧ u (x t) < u y}

/-- The entire family of rationalizing common restrictions, including unrestricted ties. -/
theorem commonExclusions_iff (hx : ∀ t, x t ∈ menu t) (D : Set A) :
    (∀ t, x t ∈ maximizers (Preference.ofUtility u) (menu t \ D)) ↔
      requiredExclusions u menu x ⊆ D ∧ ∀ t, x t ∉ D := by
  constructor
  · intro h
    refine ⟨?_, fun t => (h t).1.2⟩
    rintro y ⟨t, hy, hlt⟩
    by_contra hn
    exact hlt.not_ge (((mem_maximizers _).mp (h t)).2 y ⟨hy, hn⟩)
  · rintro ⟨hD, keep⟩ t
    refine ⟨⟨hx t, keep t⟩, ?_⟩
    intro y hy
    exact le_of_not_gt fun hlt => hy.2 (hD ⟨t, hy.1, hlt⟩)

/-- Whenever the data admit a common restriction, the required exclusions are least
under inclusion. No finiteness or tie-breaking assumption is needed. -/
theorem isLeast_requiredExclusions (hx : ∀ t, x t ∈ menu t)
    (h : ∃ D : Set A, ∀ t, x t ∈ maximizers (Preference.ofUtility u) (menu t \ D)) :
    IsLeast {D : Set A | ∀ t, x t ∈ maximizers (Preference.ofUtility u) (menu t \ D)}
      (requiredExclusions u menu x) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨sub, keep⟩ := (commonExclusions_iff u menu x hx D).mp hD
  exact ⟨(commonExclusions_iff u menu x hx _).mpr
    ⟨Set.Subset.rfl, fun t ht => keep t (sub ht)⟩,
    fun E hE => ((commonExclusions_iff u menu x hx E).mp hE).1⟩

/-- The model fails exactly when a strictly better advertised option is chosen elsewhere. -/
theorem no_commonExclusions_iff (hx : ∀ t, x t ∈ menu t) :
    (¬ ∃ D : Set A, ∀ t, x t ∈ maximizers (Preference.ofUtility u) (menu t \ D)) ↔
      ∃ s t, x s ∈ menu t ∧ u (x t) < u (x s) := by
  constructor
  · intro h
    by_contra hn
    apply h
    refine ⟨requiredExclusions u menu x, (commonExclusions_iff u menu x hx _).mpr
      ⟨Set.Subset.rfl, ?_⟩⟩
    rintro s ⟨t, ht, hlt⟩
    exact hn ⟨s, t, ht, hlt⟩
  · rintro ⟨s, t, ht, hlt⟩ ⟨D, hD⟩
    obtain ⟨sub, keep⟩ := (commonExclusions_iff u menu x hx D).mp hD
    exact keep s (sub ⟨t, ht, hlt⟩)

end MathEconLib.RevealedPreference
