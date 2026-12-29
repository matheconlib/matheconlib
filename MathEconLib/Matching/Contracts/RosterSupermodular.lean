/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.RosterStableSets

/-!
# Supermodular hospital payoffs

Payoffs may be partially ordered. For each assignment `A`, the hospital's
choice from the improvement menu must yield strictly higher payoff than every
other assignment weakly above `A` in the doctors' rankings.
Under hospital IRC, the stable assignments are precisely the fixed points,
those assignments `A` that maximize the payoff on their own upper set.
Supermodularity makes these fixed points closed under the doctorwise
worse term. Feasibility on other menus plays no role.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {S X P : Type*} (seller : X → S) {W : Set S} {C : ChoiceFunction X}
  [∀ i, LinearOrder {x : X // seller x = i}]
  [AddCommMonoid P] [PartialOrder P] [IsOrderedCancelAddMonoid P]

/-- If a supermodular payoff has a strict maximizer on each improvement menu
and the hospital chooses it, stable assignments on the given roster are closed under meet. -/
theorem rosterMarket_infClosed_stable_of_supermodular
    (hCIRC : C.Consistent)
    (u : RosterAssignment seller W → P)
    (hSupermod : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hMax : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    InfClosed {A : RosterAssignment seller W | (rosterMarket seller C).Stable A.terms} := by
  intro A hA B hB
  let M := A ⊓ B
  obtain ⟨Z, hMZ, hCZ, hZmax⟩ := hMax M
  have hStableMax (P : RosterAssignment seller W) (hP : (rosterMarket seller C).Stable P.terms)
      (Q : RosterAssignment seller W) (hPQ : P ≤ Q) : u Q ≤ u P := by
    obtain ⟨H, _, hCH, hHmax⟩ := hMax P
    have hFeas : Set.InjOn seller (C P.improvementMenu \ P.terms) := by
      rw [hCH]
      exact H.injOn_terms.mono Set.sdiff_subset
    have hHP : H = P := RosterAssignment.terms_injective
      (hCH.symm.trans
        ((rosterMarket_stable_terms_iff_of_feasible_new seller hCIRC P hFeas).mp hP))
    subst H
    by_cases hQP : Q = P
    · rw [hQP]
    · exact (hHmax Q hPQ hQP).le
  have hZle (P : RosterAssignment seller W) (hMP : M ≤ P)
      (hP : (rosterMarket seller C).Stable P.terms) : Z ≤ P := by
    by_contra hn
    have hInfNe : Z ⊓ P ≠ Z := fun h ↦ hn (inf_eq_left.mp h)
    have hInf : u (Z ⊓ P) < u Z := hZmax _ (le_inf hMZ hMP) hInfNe
    have hSup : u (Z ⊔ P) ≤ u P := hStableMax P hP _ le_sup_right
    have hsum : u (Z ⊔ P) + u (Z ⊓ P) < u Z + u P :=
      (add_lt_add_of_le_of_lt hSup hInf).trans_eq (add_comm _ _)
    exact (not_lt_of_ge (hSupermod Z P)) hsum
  have hZM : Z = M := le_antisymm (le_inf (hZle A inf_le_left hA) (hZle B inf_le_right hB)) hMZ
  exact rosterMarket_stable_terms_of_eq seller hCIRC M (by rw [hCZ, hZM])

/-- Supermodular term payoffs give a substitutable IRC completion that preserves
exactly the original stable set of a hospital with term-independent staffing. -/
theorem roster_exact_whole_stable_set_of_supermodular [Finite X]
    {R : ChoiceFunction S}
    (hRoster : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (u : RosterAssignment seller (R (Set.range seller)) → P)
    (hSupermod : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hMax : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (rosterMarket seller D).Stable A} = {A | (rosterMarket seller C).Stable A} := by
  have hFeas (A : RosterAssignment seller (R (Set.range seller)))
      (_ : (rosterMarket seller C).Stable A.terms) :
      Set.InjOn seller (C A.improvementMenu \ A.terms) := by
    obtain ⟨Q, _, hCQ, _⟩ := hMax A
    rw [hCQ]
    exact Q.injOn_terms.mono Set.sdiff_subset
  exact (roster_exact_whole_stable_set_iff_of_feasible_new hRoster hFeas hRSub hRIRC hCIRC).mpr
    (rosterMarket_infClosed_stable_of_supermodular seller hCIRC u hSupermod hMax)

end MathEconLib.Matching
