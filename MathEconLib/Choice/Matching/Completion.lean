/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Choice.Conditions
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Set.Function

/-!
# Completion and substitutable completability

These conditions use a map assigning each alternative to a matching partner,
without requiring a market or specified market sides. The binder `counterparty`
denotes this map. This module contains the definitions of completion and both
bare and consistent substitutable completability, together with their
elementary properties.

`IsCompletionOf` uses the completion formula in Hatfield–Kominers,
*The theory of matching with contracts* (2025), §6.1, the unnumbered
definition immediately before Definition 6.1, p. 471; Definition 6.1
on that page defines substitutable completability
(DOI 10.1016/bs.hesmat.2025.10.005). The formula is exposed here on
arbitrary choice functions; the survey applies it to many-to-one original
choice and assumes IRC throughout (p. 413).
For compatibility, `C.IsCompletionOf counterparty D` means that **D** is
a completion of **C**. Completion and substitutable completability do not
include IRC as Lean predicates. `HasConsistentSubstitutableCompletion`
states the stronger existence hypothesis explicitly, accounting for the
survey's standing IRC convention.

For instance, take a menu consisting of two contracts with the same doctor. If a
completion selects just one, the original hospital must have selected that very
contract. Selecting both allows the completion to differ. A doctor who accepts at
most one contract cannot sign both in a stable outcome, but the hospital's response
to the two offers can still affect which outcomes are blocked.

The greatest unrestricted completion takes all offers on any menu with repeated
counterparties. The greatest substitutable completion, when it exists, may be smaller.

A completion need not enlarge the original choices pointwise. The result
`IsCompletionOf.unilaterallySubstitutable_of_le` and the hull
characterization in
`MathEconLib.Choice.Matching.Relationships`
therefore state the extra pointwise inclusion separately. Consequences for
preference-induced choice are in
`MathEconLib.Choice.Matching.Preferences`.
-/

@[expose] public section

namespace MathEconLib.Choice

namespace ChoiceFunction

variable {A : Type*} {X : Type*}

section Defs

variable (counterparty : X → A) (C : ChoiceFunction X)

/-- `C'` is a **completion** of `C`: on every menu it either agrees with `C`
or chooses at least two contracts with a common counterparty
(Hatfield–Kominers 2025, §6.1, unnumbered definition before Definition 6.1,
p. 471). This formula does not include the survey's standing IRC assumption. -/
def IsCompletionOf (C' : ChoiceFunction X) : Prop :=
  ∀ Y, C' Y = C Y ∨
    ∃ x ∈ C' Y, ∃ x' ∈ C' Y, x ≠ x' ∧ counterparty x = counterparty x'

/-- **Substitutable completability**: some completion is substitutable
(Hatfield–Kominers 2025, Definition 6.1, p. 471).
This Lean predicate does not assert IRC of that completion; the survey
assumes IRC throughout (p. 413). Existence reductions use
`HasConsistentSubstitutableCompletion` below. -/
def SubstitutablyCompletable : Prop :=
  ∃ C' : ChoiceFunction X, C.IsCompletionOf counterparty C' ∧ C'.Substitutable

/-- A completion satisfying both the substitutability condition and IRC.
The existential witnesses must be the same choice function: separate
existence of a substitutable completion and a consistent completion is
not the hypothesis needed for existence of stable outcomes. -/
def HasConsistentSubstitutableCompletion : Prop :=
  ∃ C' : ChoiceFunction X,
    C.IsCompletionOf counterparty C' ∧ C'.Substitutable ∧ C'.Consistent

end Defs

/-- Every choice function is a completion of itself. -/
theorem isCompletionOf_refl (counterparty : X → A) (C : ChoiceFunction X) :
    C.IsCompletionOf counterparty C :=
  fun _ => Or.inl rfl

/-- Completing a completion gives a completion of the original choice function. -/
theorem IsCompletionOf.trans {counterparty : X → A}
    {C D E : ChoiceFunction X}
    (hCD : C.IsCompletionOf counterparty D)
    (hDE : D.IsCompletionOf counterparty E) :
    C.IsCompletionOf counterparty E := by
  intro Y
  rcases hDE Y with hED | hE
  · rw [hED]
    exact hCD Y
  · exact Or.inr hE

/-- A completion must agree with the original choice function whenever its
chosen set has at most one contract per counterparty. -/
theorem IsCompletionOf.eq_of_injOn {counterparty : X → A}
    {C D : ChoiceFunction X} (hCD : C.IsCompletionOf counterparty D)
    {Y : Set X} (hY : Set.InjOn counterparty (D Y)) :
    D Y = C Y := by
  rcases hCD Y with h | ⟨x, hx, x', hx', hne, heq⟩
  · exact h
  · exact (hne (hY hx hx' heq)).elim

/-- To verify completion, it suffices to check agreement on menus where
the proposed completion chooses at most one term per counterparty. -/
theorem isCompletionOf_iff_eq_of_injOn {counterparty : X → A} {C D : ChoiceFunction X} :
    C.IsCompletionOf counterparty D ↔
      ∀ Y, Set.InjOn counterparty (D Y) → D Y = C Y := by
  refine ⟨fun h _ hf ↦ h.eq_of_injOn hf, ?_⟩
  intro h Y
  by_cases hf : Set.InjOn counterparty (D Y)
  · exact Or.inl (h Y hf)
  · unfold Set.InjOn at hf
    push Not at hf
    obtain ⟨x, hx, y, hy, he, hn⟩ := hf
    exact Or.inr ⟨x, hx, y, hy, hn, he⟩

/-- In particular, a completion agrees with the original choice function on every
many-to-one-feasible menu. -/
theorem IsCompletionOf.eq_of_injOn_menu {counterparty : X → A}
    {C D : ChoiceFunction X} (hCD : C.IsCompletionOf counterparty D)
    {Y : Set X} (hY : Set.InjOn counterparty Y) :
    D Y = C Y := by
  apply hCD.eq_of_injOn
  intro x hx x' hx' heq
  exact hY (D.choose_subset Y hx) (D.choose_subset Y hx') heq

/-- The pointwise greatest unrestricted completion. On menus with repeated
counterparties it takes every offer. It need not be substitutable or satisfy IRC. -/
noncomputable def unrestrictedCompletion (counterparty : X → A) (C : ChoiceFunction X) :
    ChoiceFunction X := by
  classical
  refine ⟨fun Y ↦ if Set.InjOn counterparty Y then C Y else Y, ?_⟩
  intro Y
  split
  · exact C.choose_subset Y
  · exact Set.Subset.rfl

/-- When two offers have the same counterparty, the unrestricted completion can
keep the entire menu, even if the original choice rejects both offers. -/
theorem unrestrictedCompletion_eq_of_not_injOn {counterparty : X → A} {Y : Set X}
    (C : ChoiceFunction X) (hY : ¬Set.InjOn counterparty Y) :
    unrestrictedCompletion counterparty C Y = Y := by
  classical
  exact ite_eq_right hY

/-- Every completion agrees on menus with distinct counterparties. On the other
menus every choice is contained in the menu itself. These two bounds are attained
by a single completion. -/
theorem isGreatest_unrestrictedCompletion (counterparty : X → A) (C : ChoiceFunction X) :
    IsGreatest {D | C.IsCompletionOf counterparty D} (unrestrictedCompletion counterparty C) := by
  classical
  constructor
  · change C.IsCompletionOf counterparty (unrestrictedCompletion counterparty C)
    apply isCompletionOf_iff_eq_of_injOn.mpr
    intro Y hY
    by_cases hf : Set.InjOn counterparty Y
    · exact ite_eq_left hf
    · exact (hf ((unrestrictedCompletion_eq_of_not_injOn C hf) ▸ hY)).elim
  · intro D hD Y
    change C.IsCompletionOf counterparty D at hD
    by_cases hY : Set.InjOn counterparty Y
    · rw [hD.eq_of_injOn_menu hY]
      exact (show unrestrictedCompletion counterparty C Y = C Y from ite_eq_left hY).ge
    · rw [unrestrictedCompletion_eq_of_not_injOn C hY]
      exact D.choose_subset Y

/-- A completion agrees on singleton menus, independently of the
counterparty map. -/
theorem IsCompletionOf.apply_singleton {counterparty : X → A}
    {C D : ChoiceFunction X} (hCD : C.IsCompletionOf counterparty D) (x : X) :
    D {x} = C {x} := by
  apply hCD.eq_of_injOn_menu
  intro y hy z hz _
  exact (Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm

/-- An enlargement which introduces no new represented counterparties is
a completion. Neither feasibility nor IRC is needed for this implication. -/
theorem isCompletionOf_of_le_of_image_subset {counterparty : X → A}
    {C D : ChoiceFunction X} (hCD : C ≤ D)
    (himage : ∀ Y, counterparty '' D Y ⊆ counterparty '' C Y) :
    C.IsCompletionOf counterparty D := by
  apply isCompletionOf_iff_eq_of_injOn.mpr
  intro Y hY
  exact (hY.image_eq_image_iff Set.Subset.rfl (hCD Y)).mp
    (Set.Subset.antisymm (himage Y) (Set.image_mono (hCD Y)))

/-- A substitutable completion which enlarges choices preserves the
counterparty of every retained, previously chosen contract under contraction.

Only the choice from the smaller menu needs to be feasible. The contract
type and the chosen sets may be infinite. -/
theorem IsCompletionOf.exists_chosen_counterparty_of_le
    {counterparty : X → A} {C D : ChoiceFunction X}
    (hcomp : C.IsCompletionOf counterparty D)
    (hD : D.Substitutable) (hCD : C ≤ D) (hIRC : C.Consistent)
    {Y Z : Set X} {x : X}
    (hfeasible : Set.InjOn counterparty (C Y))
    (hYZ : Y ⊆ Z) (hxY : x ∈ Y) (hxZ : x ∈ C Z) :
    ∃ y ∈ C Y, counterparty y = counterparty x := by
  classical
  by_contra hnone
  have hVY : insert x (C Y) ⊆ Y :=
    Set.insert_subset hxY (C.choose_subset Y)
  have hV : Set.InjOn counterparty (insert x (C Y)) := by
    intro y hy z hz heq
    rcases hy with rfl | hy
    · rcases hz with rfl | hz
      · rfl
      · exact (hnone ⟨z, hz, heq.symm⟩).elim
    · rcases hz with rfl | hz
      · exact (hnone ⟨y, hy, heq⟩).elim
      · exact hfeasible hy hz heq
  have hCV : C (insert x (C Y)) = C Y :=
    hIRC (fun _ hy => Set.mem_insert_of_mem x hy) hVY
  have hxDV : x ∈ D (insert x (C Y)) :=
    (substitutable_iff_chernoff.mp hD)
      (fun _ hy => hYZ (hVY hy))
      ⟨hCD Z hxZ, Set.mem_insert x (C Y)⟩
  rw [hcomp.eq_of_injOn_menu hV, hCV] at hxDV
  exact hnone ⟨x, hxDV, rfl⟩

/-- Substitutable completions preserve support. A contract chosen by the
completion is chosen from its singleton menu by substitutability, and on
that menu the completion agrees with the original choice.

This is the support lemma needed to assemble individual completions into
a `Market`; it does not assume that completions already satisfy a support
condition. -/
theorem IsCompletionOf.preserves_support {counterparty : X → A}
    {C D : ChoiceFunction X} (hCD : C.IsCompletionOf counterparty D)
    (hD : D.Substitutable) {P : Set X} (hC : ∀ Y, C Y ⊆ P) :
    ∀ Y, D Y ⊆ P := by
  intro Y x hx
  have hsmall : ({x} : Set X) ⊆ Y := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact D.choose_subset Y hx
  have hxsmall : x ∈ D ({x} : Set X) :=
    (substitutable_iff_chernoff.mp hD) hsmall ⟨hx, Set.mem_singleton x⟩
  rw [hCD.apply_singleton x] at hxsmall
  exact hC {x} hxsmall

/-- The identity completion witnesses completability of a substitutable
choice function. -/
theorem Substitutable.substitutablyCompletable {C : ChoiceFunction X}
    (hC : C.Substitutable) (counterparty : X → A) :
    C.SubstitutablyCompletable counterparty :=
  ⟨C, isCompletionOf_refl counterparty C, hC⟩

/-- Substitutability and IRC provide a completion with both properties. -/
theorem Substitutable.hasConsistentSubstitutableCompletion {C : ChoiceFunction X}
    (hC : C.Substitutable) (hIRC : C.Consistent) (counterparty : X → A) :
    C.HasConsistentSubstitutableCompletion counterparty :=
  ⟨C, isCompletionOf_refl counterparty C, hC, hIRC⟩

/-- We can forget IRC of the completion. -/
theorem HasConsistentSubstitutableCompletion.substitutablyCompletable
    {counterparty : X → A} {C : ChoiceFunction X}
    (hC : C.HasConsistentSubstitutableCompletion counterparty) :
    C.SubstitutablyCompletable counterparty := by
  obtain ⟨D, hcomp, hsub, _hIRC⟩ := hC
  exact ⟨D, hcomp, hsub⟩

end ChoiceFunction

end MathEconLib.Choice
