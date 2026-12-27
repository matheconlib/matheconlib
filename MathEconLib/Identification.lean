/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.Data.Set.Image

/-!
# Identified sets and point identification

An admissible model must reproduce the observation and attain the proposed target value
simultaneously. Both maps are explicit so several targets can be studied on the same set
of compatible models. An impossible observation gives the empty identified set.

## References

Alfred Galichon and Marc Henry (2021), [Dilation Bootstrap](https://arxiv.org/abs/2102.04457),
Definition 1, p. 8. This formulation abstracts from distributional witnesses to arbitrary
models and target maps. Adapted from Tetsuya Kaji's Lean development
`Econometrics.Identification.IdentifiedSet`.
-/

@[expose] public section

namespace MathEconLib.Identification

variable {Model Obs Target : Type*}

/-- Target values attained by admissible models reproducing the observation. -/
def identifiedSet (M : Set Model) (O : Model → Obs) (T : Model → Target) (p : Obs) : Set Target :=
  T '' (M ∩ O ⁻¹' {p})

/-- A unique attainable target value at the observation, including a feasibility requirement. -/
def IsPointIdentified (M : Set Model) (O : Model → Obs) (T : Model → Target) (p : Obs) : Prop :=
  ∃ t, identifiedSet M O T p = {t}

variable {M : Set Model} {O : Model → Obs} {T : Model → Target} {p : Obs}

/-- A single model witnesses both compatibility and attainment. -/
@[simp]
theorem mem_identifiedSet {t : Target} :
    t ∈ identifiedSet M O T p ↔ ∃ m ∈ M, O m = p ∧ T m = t := by
  simp only [identifiedSet, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, and_assoc]

/-- Point identification amounts to constancy on a nonempty observational fiber. -/
theorem isPointIdentified_iff :
    IsPointIdentified M O T p ↔
      ∃ m ∈ M, O m = p ∧ ∀ m' ∈ M, O m' = p → T m' = T m := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hmem, hu⟩ := Set.eq_singleton_iff_unique_mem.mp ht
    obtain ⟨m, hm, hp, rfl⟩ := mem_identifiedSet.mp hmem
    exact ⟨m, hm, hp, fun m' hm' hp' => hu _ (mem_identifiedSet.mpr ⟨m', hm', hp', rfl⟩)⟩
  · rintro ⟨m, hm, hp, hu⟩
    refine ⟨T m, Set.eq_singleton_iff_unique_mem.mpr
      ⟨mem_identifiedSet.mpr ⟨m, hm, hp, rfl⟩, ?_⟩⟩
    intro t ht
    obtain ⟨m', hm', hp', rfl⟩ := mem_identifiedSet.mp ht
    exact hu m' hm' hp'

/-- Two compatible models with different target values refute point identification. -/
theorem not_isPointIdentified_of_ne {m₁ m₂ : Model}
    (hm₁ : m₁ ∈ M) (hp₁ : O m₁ = p) (hm₂ : m₂ ∈ M) (hp₂ : O m₂ = p)
    (hne : T m₁ ≠ T m₂) : ¬ IsPointIdentified M O T p := by
  intro h
  obtain ⟨_, _, _, hu⟩ := isPointIdentified_iff.mp h
  exact hne ((hu m₁ hm₁ hp₁).trans (hu m₂ hm₂ hp₂).symm)

/-- The identified set is empty exactly when the data are incompatible with the model class. -/
theorem identifiedSet_eq_empty_iff :
    identifiedSet M O T p = ∅ ↔ ¬ ∃ m ∈ M, O m = p := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨m, hm, hp⟩
    exact h (T m) (mem_identifiedSet.mpr ⟨m, hm, hp, rfl⟩)
  · intro h t ht
    obtain ⟨m, hm, hp, _⟩ := mem_identifiedSet.mp ht
    exact h ⟨m, hm, hp⟩

end MathEconLib.Identification
