/-
Copyright (c) 2026 Scott Duke Kominers, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, Tetsuya Kaji
-/
module

public import MathEconLib.Choice.Induced
public import MathEconLib.Choice.Matching.Relationships

/-!
# Choice from matching preferences and its completions

A map assigns each alternative to a matching partner. `FeasibleBundle`
restricts bundles to at most one alternative per partner;
`ofFeasibleBundleOrder` specializes `ofBundleOrder` to preferences over
these bundles. The only extra data is the map: the construction does not
require a matching market or weak-substitutability or completion conditions.
The binder `counterparty` denotes this matching-partner map throughout.

This restriction on admissible bundles is distinct from availability at a
menu: an admissible bundle is available when it is contained in that menu.
If no greatest available bundle exists, the choice is empty. The chosen
bundle satisfies the partner restriction on arbitrary types, and preference
maximization supplies consistency on finite alternative types.

The completion corollaries connect preference-induced choice with the
conditions in `MathEconLib.Choice.Matching.Completion`.
Singleton-or-empty preferences admit the identity completion. For choices
over more general bundles, unilateral substitutability and feasibility give
a completion through the substitute hull. These finite-alternative results
obtain IRC from preference maximization; they construct a completed choice
function, not a completed linear preference order. The general hull
relationships are in `MathEconLib.Choice.Matching.Relationships`.

## Intended applications

The five completion corollaries are helpers for planned many-to-one
matching-with-contracts applications, including cadet–branch matching, in
https://github.com/matheconlib/matheconlib/issues/38. The market-level reduction is in
`MathEconLib.Matching.Contracts.Completion`. For bundle preferences, unilateral
substitutability remains an explicit hypothesis; finite preference maximization
supplies IRC, and the feasible-bundle representation supplies at most one
contract per partner. The many-to-one preference constructor is in
`MathEconLib.Matching.Contracts.ManyToOne`; the market reduction requires
IRC of the original choices and the chosen substitutable completions.

-/

@[expose] public section

/-! ## Feasible bundles and induced choice -/

namespace MathEconLib.Choice

universe u v

namespace ChoiceFunction

variable {α : Type u} {β : Type v}

section CounterpartyFeasibility

variable {A : Type*}

/-- If every represented bundle is counterparty-feasible, then the
preference-induced choice is counterparty-feasible.

No finiteness assumption is needed. -/
theorem injOn_ofBundleOrder
    {counterparty : α → A}
    (pref : LinearOrder β)
    (bundle : β ↪ Set α)
    (hbundle : ∀ b, Set.InjOn counterparty (bundle b))
    (Y : Set α) :
    Set.InjOn counterparty (ofBundleOrder pref bundle Y) := by
  intro x hx y hy hxy
  obtain ⟨b, hb, hxb, hmax⟩ :=
    (mem_ofBundleOrder pref bundle).mp hx
  have hchoice : ofBundleOrder pref bundle Y = bundle b :=
    ofBundleOrder_eq_of_max pref bundle hb hmax
  have hyb : y ∈ bundle b := by
    rw [← hchoice]
    exact hy
  exact hbundle b hxb hyb hxy

/-- Bundles containing at most one alternative per counterparty. -/
abbrev FeasibleBundle (counterparty : α → A) :=
  {S : Set α // Set.InjOn counterparty S}

/-- Represent a counterparty-feasible bundle by its underlying set. -/
def feasibleBundleEmbedding (counterparty : α → A) :
    FeasibleBundle counterparty ↪ Set α where
  toFun := fun S => S.val
  inj' := by
    intro S T h
    exact Subtype.ext h

/-- Choice induced by preferences over counterparty-feasible bundles.

A represented bundle is available at a menu when it is contained in
that menu. If no greatest available bundle exists, then the choice is
empty, as in `ofBundleOrder`. -/
def ofFeasibleBundleOrder
    (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty)) :
    ChoiceFunction α :=
  ofBundleOrder pref (feasibleBundleEmbedding counterparty)

@[simp] theorem mem_ofFeasibleBundleOrder
    (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty))
    {Y : Set α} {x : α} :
    x ∈ ofFeasibleBundleOrder counterparty pref Y ↔
      ∃ b : FeasibleBundle counterparty,
        b.val ⊆ Y ∧
        x ∈ b.val ∧
        ∀ c : FeasibleBundle counterparty,
          c.val ⊆ Y → pref.le c b := by
  exact mem_ofBundleOrder
    pref (feasibleBundleEmbedding counterparty)

/-- Counterparty feasibility is built into the represented family. -/
theorem injOn_ofFeasibleBundleOrder
    (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty))
    (Y : Set α) :
    Set.InjOn counterparty
      (ofFeasibleBundleOrder counterparty pref Y) := by
  exact injOn_ofBundleOrder
    (counterparty := counterparty)
    pref
    (feasibleBundleEmbedding counterparty)
    (fun b => b.property)
    Y

/-- On a finite contract type, preference maximization supplies IRC. -/
theorem consistent_ofFeasibleBundleOrder
    [Finite α]
    (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty)) :
    (ofFeasibleBundleOrder counterparty pref).Consistent := by
  exact consistent_ofBundleOrder
    pref (feasibleBundleEmbedding counterparty)

/-- With finitely many counterparties and arbitrarily many contracts, IRC is equivalent to
attainment on every menu.
Suggested and proved by [Tetsuya Kaji](https://github.com/matheconlib/matheconlib/pull/1949#pullrequestreview-6541465524). -/
theorem consistent_ofFeasibleBundleOrder_iff [Finite A] (counterparty : α → A)
    (pref : LinearOrder (FeasibleBundle counterparty)) :
    (ofFeasibleBundleOrder counterparty pref).Consistent ↔
      ∀ Y, HasBundleOptimum pref (feasibleBundleEmbedding counterparty) Y :=
  (consistent_ofBundleOrder_iff_of_finite_bundles pref _ fun b ↦
    Set.Finite.of_injOn (Set.mapsTo_univ counterparty _) b.property Set.finite_univ).trans
    ⟨fun h Y ↦ h Y ⟨⟨∅, Set.injOn_empty _⟩, Set.empty_subset Y⟩, fun h Y _ ↦ h Y⟩

end CounterpartyFeasibility

end ChoiceFunction

end MathEconLib.Choice

namespace MathEconLib.Choice

namespace ChoiceFunction

variable {A : Type*} {X : Type*}

/-! ## Identity completions for singleton preferences -/

/-- Singleton-or-empty preferences admit the identity completion,
for every counterparty map. -/
theorem hasConsistentSubstitutableCompletion_ofOptionLinearOrder
    [Finite X]
    (counterparty : X → A)
    (pref : LinearOrder (Option X)) :
    ChoiceFunction.HasConsistentSubstitutableCompletion
      counterparty (ofOptionLinearOrder pref) := by
  refine ⟨ofOptionLinearOrder pref, ?_, ?_, ?_⟩
  · exact isCompletionOf_refl counterparty (ofOptionLinearOrder pref)
  · exact substitutable_ofOptionLinearOrder pref
  · exact consistent_ofOptionLinearOrder pref

/-- The singleton restriction of set preferences admits the identity
completion, for every counterparty map. -/
theorem hasConsistentSubstitutableCompletion_ofSingletonSetLinearOrder
    [Finite X]
    (counterparty : X → A)
    (pref : LinearOrder (Set X)) :
    ChoiceFunction.HasConsistentSubstitutableCompletion
      counterparty (ofSingletonSetLinearOrder pref) := by
  refine ⟨ofSingletonSetLinearOrder pref, ?_, ?_, ?_⟩
  · exact isCompletionOf_refl counterparty
      (ofSingletonSetLinearOrder pref)
  · exact substitutable_ofSingletonSetLinearOrder pref
  · exact consistent_ofSingletonSetLinearOrder pref

/-! ## Completions for represented bundles -/

/-- The unilateral-substitutability completion implication for preferences
over represented many-to-one-feasible bundles.

IRC follows from preference maximization on a finite contract type.
Feasibility follows from feasibility of every represented bundle. -/
theorem hasConsistentSubstitutableCompletion_ofBundleOrder
    [Finite X] {β : Type*}
    (counterparty : X → A)
    (pref : LinearOrder β)
    (bundle : β ↪ Set X)
    (hbundle : ∀ b, Set.InjOn counterparty (bundle b))
    (hUS :
      (ofBundleOrder pref bundle).UnilaterallySubstitutable
        counterparty) :
    (ofBundleOrder pref bundle).HasConsistentSubstitutableCompletion
      counterparty := by
  apply hUS.hasConsistentSubstitutableCompletion
  · exact consistent_ofBundleOrder pref bundle
  · exact injOn_ofBundleOrder pref bundle hbundle

/-! ### Feasible-bundle and set preferences

These corollaries use the finite unilateral-substitutability completion
theorem in `MathEconLib.Choice.Matching.Relationships`.

The original choice is induced by preferences. The completion witness
is the substitute hull; no completed linear preference order is
constructed.
-/

/-- For preferences over counterparty-feasible bundles, neither
feasibility nor IRC needs to be supplied separately. -/
theorem hasConsistentSubstitutableCompletion_ofFeasibleBundleOrder
    [Finite X]
    (counterparty : X → A)
    (pref : LinearOrder (FeasibleBundle counterparty))
    (hUS :
      UnilaterallySubstitutable counterparty
        (ofFeasibleBundleOrder counterparty pref)) :
    HasConsistentSubstitutableCompletion counterparty
      (ofFeasibleBundleOrder counterparty pref) := by
  exact UnilaterallySubstitutable.hasConsistentSubstitutableCompletion
    hUS
    (consistent_ofFeasibleBundleOrder counterparty pref)
    (injOn_ofFeasibleBundleOrder counterparty pref)

/-- For unrestricted set preferences, counterparty feasibility of the
actual choices must be supplied separately.

IRC follows from preference maximization on a finite contract type. -/
theorem hasConsistentSubstitutableCompletion_ofSetLinearOrder
    [Finite X]
    (counterparty : X → A)
    (pref : LinearOrder (Set X))
    (hfeasible :
      ∀ Y, Set.InjOn counterparty (ofSetLinearOrder pref Y))
    (hUS :
      (ofSetLinearOrder pref).UnilaterallySubstitutable counterparty) :
    (ofSetLinearOrder pref).HasConsistentSubstitutableCompletion
      counterparty := by
  exact hUS.hasConsistentSubstitutableCompletion
    (consistent_ofSetLinearOrder pref)
    hfeasible

end ChoiceFunction

end MathEconLib.Choice
