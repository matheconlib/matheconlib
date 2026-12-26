/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Basic

/-!
# Menu-indexed stochastic choice and common mixtures

Each observed nonempty finite menu carries a normalized lottery over its
alternatives. A common mixture uses a fixed, globally defined finite dictionary
of deterministic choice types. The completion theorem preserves that dictionary
and does not require the ambient alternative universe to be finite.

## References and provenance

Menu-indexed adapter developed by Victor H. Aguiar for MathEconLib.
-/

@[expose] public section

set_option autoImplicit false

open BigOperators
open MathEconLib.Probability

namespace MathEconLib.Choice.Stochastic.Menus

universe u v

/-- Nonempty finite menus, including when the ambient universe is infinite. -/
abbrev Menu (X : Type u) := {A : Finset X // A.Nonempty}

/-- Each observed menu carries its own normalized distribution on its alternatives. -/
abbrev Rule {X : Type u} (D : Set (Menu X)) := (A : D) → FinDist ↥A.1.1

variable {X : Type u} {D E : Set (Menu X)}

/-- Restrict a stochastic choice rule to a smaller observed menu domain. -/
def restrict (h : D ⊆ E) (p : Rule E) : Rule D := fun A => p ⟨A.1, h A.2⟩

@[simp] theorem restrict_apply (h : D ⊆ E) (p : Rule E) (A : D) :
    restrict h p A = p ⟨A.1, h A.2⟩ := rfl

theorem normalized (p : Rule D) (A : D) : ∑ x, (p A).pmf x = 1 :=
  (p A).sum_one

/-- A deterministic type specifies a choice on every nonempty finite menu. -/
abbrev Deterministic (X : Type u) := (A : Menu X) → ↥A.1

variable {I : Type v} [Fintype I]

/-- One distribution over a fixed dictionary is used across all observed menus. -/
noncomputable def mixedRule (D : Set (Menu X)) (types : I → Deterministic X)
    (weights : FinDist I) : Rule D := by
  classical
  exact fun A => FinDist.finMixture weights (fun i => FinDist.pure (types i A.1))

@[simp] theorem restrict_mixedRule (h : D ⊆ E) (types : I → Deterministic X)
    (weights : FinDist I) :
    restrict h (mixedRule E types weights) = mixedRule D types weights := rfl

/-- Common-mixture rationalization relative to the declared dictionary. -/
def IsCommonMixture (types : I → Deterministic X) (p : Rule D) : Prop :=
  ∃ weights : FinDist I, p = mixedRule D types weights

/-- Exact existential completion with the same globally defined dictionary.
It does not assert uniqueness or identification on unobserved menus. -/
theorem commonMixture_iff_full_extension (types : I → Deterministic X) (p : Rule D) :
    IsCommonMixture types p ↔
      ∃ q : Rule (Set.univ : Set (Menu X)), IsCommonMixture types q ∧
        restrict (Set.subset_univ D) q = p := by
  constructor
  · rintro ⟨weights, rfl⟩
    exact ⟨mixedRule Set.univ types weights, ⟨weights, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨weights, rfl⟩, h⟩
    exact ⟨weights, h.symm⟩

end MathEconLib.Choice.Stochastic.Menus
