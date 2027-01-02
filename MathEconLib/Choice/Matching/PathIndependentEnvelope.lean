/-
Copyright (c) 2026 Scott Duke Kominers and Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, Bo Cowgill
-/
module

public import MathEconLib.Choice.PathIndependentMinorant
public import MathEconLib.Choice.Matching.SubstituteEnvelope

/-!
# The path-independent envelope

The greatest path-independent minorant of the substitute envelope is the
canonical candidate for a completion satisfying both substitutability and IRC.
It is a completion exactly when such a completion exists, and is then the greatest such
completion under pointwise inclusion of chosen contracts. The original rule need not satisfy IRC.
If the original rule satisfies IRC, bare and consistent substitutable completability
are equivalent by the repair argument below.
All results apply to arbitrary contract types.

The envelope results in this module were developed for an in-preparation writeup
on substitute completions and stable outcomes.
-/

@[expose] public section

namespace MathEconLib.Choice.ChoiceFunction

variable {X A : Type*} {counterparty : X → A} {C D : ChoiceFunction X}

/-- The greatest path-independent rule below the substitute envelope. -/
def pathIndependentEnvelope (counterparty : X → A) (C : ChoiceFunction X) :
    ChoiceFunction X := (substituteEnvelope counterparty C).pathIndependentMinorant

theorem pathIndependentEnvelope_pathIndependent (counterparty : X → A)
    (C : ChoiceFunction X) : (pathIndependentEnvelope counterparty C).PathIndependent :=
  pathIndependentMinorant_pathIndependent _

theorem pathIndependentEnvelope_le_substituteEnvelope (counterparty : X → A)
    (C : ChoiceFunction X) :
    pathIndependentEnvelope counterparty C ≤ substituteEnvelope counterparty C :=
  pathIndependentMinorant_le _

/-- Every substitutable IRC completion lies below the path-independent envelope. -/
theorem IsCompletionOf.le_pathIndependentEnvelope
    (hcomp : C.IsCompletionOf counterparty D)
    (hsub : D.Substitutable) (hIRC : D.Consistent) :
    D ≤ pathIndependentEnvelope counterparty C :=
  le_pathIndependentMinorant (hsub.pathIndependent hIRC)
    (hcomp.le_substituteEnvelope hsub)

/-- If `K` lies below the substitute envelope and above a path-independent completion `D` of `C`,
its greatest path-independent minorant completes `C`. The IRC condition is satisfied by the
witnessing completion `D`. -/
theorem pathIndependentMinorant_isCompletionOf_of_le_substituteEnvelope {K : ChoiceFunction X}
    (hKU : K ≤ substituteEnvelope counterparty C) (hcomp : C.IsCompletionOf counterparty D)
    (hD : D.PathIndependent) (hDK : D ≤ K) :
    C.IsCompletionOf counterparty K.pathIndependentMinorant := by
  classical
  let P := K.pathIndependentMinorant
  have hDP : D ≤ P := le_pathIndependentMinorant hD hDK
  have hPU : P ≤ substituteEnvelope counterparty C :=
    (pathIndependentMinorant_le K).trans hKU
  intro Y
  by_cases hfeas : Set.InjOn counterparty (P Y)
  · left
    have hDY : D Y = C Y := hcomp.eq_of_injOn (hfeas.mono (hDP Y))
    have hDF : D (P Y) = D Y := hD.consistent (hDP Y) (P.choose_subset Y)
    have hCF : C (P Y) = C Y := (hcomp.eq_of_injOn_menu hfeas).symm.trans (hDF.trans hDY)
    apply Set.Subset.antisymm _ (hDY ▸ hDP Y)
    intro x hx
    have hxC := (hPU Y hx).2 (P Y) (P.choose_subset Y) hfeas hx
    rwa [hCF] at hxC
  · right
    simp only [Set.InjOn] at hfeas
    push Not at hfeas
    obtain ⟨x, hx, y, hy, heq, hne⟩ := hfeas
    exact ⟨x, hx, y, hy, hne, heq⟩

/-- If `C` admits a substitutable completion satisfying IRC, its path-independent envelope
is a completion of `C`. -/
theorem pathIndependentEnvelope_isCompletionOf_of_hasConsistentSubstitutableCompletion
    (hC : C.HasConsistentSubstitutableCompletion counterparty) :
    C.IsCompletionOf counterparty (pathIndependentEnvelope counterparty C) := by
  obtain ⟨D, hcomp, hsub, hcons⟩ := hC
  exact pathIndependentMinorant_isCompletionOf_of_le_substituteEnvelope le_rfl hcomp
    (hsub.pathIndependent hcons) (hcomp.le_substituteEnvelope hsub)

/-- The canonical candidate exactly tests consistent substitutable completability. -/
theorem hasConsistentSubstitutableCompletion_iff_pathIndependentEnvelope_isCompletionOf :
    C.HasConsistentSubstitutableCompletion counterparty ↔
      C.IsCompletionOf counterparty (pathIndependentEnvelope counterparty C) := by
  constructor
  · exact pathIndependentEnvelope_isCompletionOf_of_hasConsistentSubstitutableCompletion
  · intro hcomp
    have hpi := pathIndependentEnvelope_pathIndependent counterparty C
    exact ⟨_, hcomp, hpi.substitutable, hpi.consistent⟩

/-- When consistent substitutable completions exist, the envelope is their greatest member. -/
theorem isGreatest_pathIndependentEnvelope
    (hC : C.HasConsistentSubstitutableCompletion counterparty) :
    IsGreatest {D : ChoiceFunction X |
      C.IsCompletionOf counterparty D ∧ D.Substitutable ∧ D.Consistent}
      (pathIndependentEnvelope counterparty C) := by
  have hpi := pathIndependentEnvelope_pathIndependent counterparty C
  exact ⟨⟨pathIndependentEnvelope_isCompletionOf_of_hasConsistentSubstitutableCompletion hC,
    hpi.substitutable, hpi.consistent⟩,
    fun _ h => h.1.le_pathIndependentEnvelope h.2.1 h.2.2⟩

/-- The path-independent sandwich describes exactly the enlarging IRC completions.
Feasibility and finite-valuedness of the original rule are not needed. -/
theorem enlarging_pathIndependent_completion_iff_sandwich (hIRC : C.Consistent) :
    (C.IsCompletionOf counterparty D ∧ D.PathIndependent ∧ C ≤ D) ↔
      (D.PathIndependent ∧ C.substituteHull ≤ D ∧
        D ≤ pathIndependentEnvelope counterparty C) := by
  constructor
  · rintro ⟨hcomp, hpi, hCD⟩
    exact ⟨hpi, substituteHull_le hpi.substitutable hCD,
      hcomp.le_pathIndependentEnvelope hpi.substitutable hpi.consistent⟩
  · rintro ⟨hpi, hHD, hDP⟩
    have hCD := (le_substituteHull C).trans hHD
    exact ⟨isCompletionOf_of_le_of_le_substituteEnvelope hIRC hCD
      (hDP.trans (pathIndependentEnvelope_le_substituteEnvelope counterparty C)), hpi, hCD⟩

/-- For a substitutable choice rule the greatest path-independent minorant is evaluated
at the largest menu whose choices fit inside the given menu. This form of Wilson's
repair (ECAI 2023, Prop. 8, doi:10.3233/FAIA230572) works even on infinite sets:
each element of the union comes from one menu,
so substitutability alone suffices to check the union. -/
theorem Substitutable.pathIndependentMinorant_apply (hD : D.Substitutable) (Y : Set X) :
    D.pathIndependentMinorant Y = D {x | ∃ V : Set X, x ∈ V ∧ D V ⊆ Y} := by
  let Z (U : Set X) := {x | ∃ V : Set X, x ∈ V ∧ D V ⊆ U}
  have extZ (U : Set X) : U ⊆ Z U := fun _ hx => ⟨U, hx, D.choose_subset U⟩
  have monoZ : Monotone Z := by
    rintro U V hUV x ⟨W, hx, hW⟩
    exact ⟨W, hx, hW.trans hUV⟩
  have fits (U : Set X) : D (Z U) ⊆ U := by
    intro x hx
    obtain ⟨V, hxV, hV⟩ := D.choose_subset (Z U) hx
    have hVZ : V ⊆ Z U := fun _ hy => ⟨V, hy, hV⟩
    exact hV (hD.mem_of_subset hVZ hx hxV)
  let F : ChoiceFunction X := { toFun := fun U => D (Z U), choose_subset := fits }
  have hFD : F ≤ D := fun U _ hx => hD.mem_of_subset (extZ U) hx (fits U hx)
  have hsub : F.Substitutable := by
    apply substitutable_iff_chernoff.mpr
    intro U V hUV x hx
    exact hD.mem_of_subset (monoZ hUV) hx.1 (extZ U hx.2)
  have hirc : F.Consistent := by
    intro U V hF hVU
    have hZ : Z V = Z U :=
      Set.Subset.antisymm (monoZ hVU) (fun _ hx => ⟨Z U, hx, hF⟩)
    exact congrArg D hZ
  have hfit : D.pathIndependentMinorant (Z Y) ⊆ Y :=
    (pathIndependentMinorant_le D (Z Y)).trans (fits Y)
  change D.pathIndependentMinorant Y = D (Z Y)
  refine Set.Subset.antisymm ?_ (le_pathIndependentMinorant (hsub.pathIndependent hirc) hFD Y)
  rw [pathIndependentMinorant_consistent D hfit (extZ Y)]
  exact pathIndependentMinorant_le D (Z Y)

/-- Cowgill's completion argument (discussion of PR #275): repair preserves
completion when the original rule satisfies IRC. No finiteness or feasibility
assumption on the original rule is needed. -/
theorem IsCompletionOf.pathIndependentMinorant (hcomp : C.IsCompletionOf counterparty D)
    (hD : D.Substitutable) (hC : C.Consistent) :
    C.IsCompletionOf counterparty D.pathIndependentMinorant := by
  intro Y
  let Z := {x | ∃ V : Set X, x ∈ V ∧ D V ⊆ Y}
  have hYZ : Y ⊆ Z := fun _ hx => ⟨Y, hx, D.choose_subset Y⟩
  have heq : D.pathIndependentMinorant Y = D Z := hD.pathIndependentMinorant_apply Y
  have hfit : D Z ⊆ Y := heq ▸ D.pathIndependentMinorant.choose_subset Y
  rw [heq]
  rcases hcomp Z with h | h
  · left
    have hCY : C Z ⊆ Y := h ▸ hfit
    exact h.trans (hC hCY hYZ).symm
  · exact Or.inr h

/-- Under IRC of the original rule, requiring the substitutable completion
itself to satisfy IRC does not change existence. -/
theorem substitutablyCompletable_iff_hasConsistentSubstitutableCompletion
    (hC : C.Consistent) :
    C.SubstitutablyCompletable counterparty ↔
      C.HasConsistentSubstitutableCompletion counterparty := by
  refine ⟨?_, fun h => h.substitutablyCompletable⟩
  rintro ⟨D, hcomp, hD⟩
  exact ⟨D.pathIndependentMinorant, hcomp.pathIndependentMinorant hD hC,
    pathIndependentMinorant_substitutable D, pathIndependentMinorant_consistent D⟩

/-- The two canonical completion tests agree for an IRC original rule.
This does not assert equality of the two envelopes. -/
theorem substituteEnvelope_isCompletionOf_iff_pathIndependentEnvelope_isCompletionOf
    (hC : C.Consistent) :
    C.IsCompletionOf counterparty (substituteEnvelope counterparty C) ↔
      C.IsCompletionOf counterparty (pathIndependentEnvelope counterparty C) :=
  (substitutablyCompletable_iff_substituteEnvelope_isCompletionOf hC).symm.trans
    ((substitutablyCompletable_iff_hasConsistentSubstitutableCompletion hC).trans
      hasConsistentSubstitutableCompletion_iff_pathIndependentEnvelope_isCompletionOf)

end MathEconLib.Choice.ChoiceFunction
