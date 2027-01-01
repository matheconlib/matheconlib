/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Basic

/-!
# Demand on normalized attractiveness vectors

The finite index includes the outside option. A point of the closed simplex
represents relative attractiveness. In a logit application a zero coordinate
removes that option from the menu. Shares are functions on the ambient space
whose behavior is restricted only on the simplex.

Existence uses continuity and preservation of faces. The separate substitution
condition compares groups of options and requires no differentiability.
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open MathEconLib.Probability

/-- The carrier of `FinDist J` as a set in the ambient vector space. -/
abbrev simplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}

variable {J : Type*} [Fintype J]

/-- Any point in the domain can be used directly as a finite probability law. -/
def asFinDist (x : J → ℝ) (hx : x ∈ simplex J) : FinDist J := ⟨x, hx⟩

/-- A continuous share map for which an absent option receives zero share.
It need not give positive share to every available option. -/
structure ShareSystem (F : (J → ℝ) → J → ℝ) : Prop where
  maps : Set.MapsTo F (simplex J) (simplex J)
  continuous : ContinuousOn F (simplex J)
  face : ∀ x ∈ simplex J, ∀ j, x j = 0 → F x j = 0

/-- When the options in a nonempty group all become more attractive and no
other option improves, the group gains total share. No individual option
inside the group is required to gain. -/
def Gains (F : (J → ℝ) → J → ℝ) : Prop :=
  ∀ x ∈ simplex J, ∀ y ∈ simplex J, ∀ S : Finset J, S.Nonempty →
    (∀ j ∈ S, y j < x j) → (∀ j ∉ S, x j ≤ y j) →
      (∑ j ∈ S, F y j) < ∑ j ∈ S, F x j

end MathEconLib.Choice.Stochastic.MixedLogit
