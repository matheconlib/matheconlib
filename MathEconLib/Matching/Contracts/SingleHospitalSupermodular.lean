/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.SingleHospitalStableSets

/-!
# Supermodular hospital payoffs

Fix the doctors' ranking profile and a fixed set of doctors. Starting at assignment `A`, suppose
the hospital chooses from the improvement menu by maximizing a payoff over assignments
each doctor weakly prefers to `A`. Require the chosen assignment to give strictly
higher payoff than every other such assignment. The payoffs may be partially ordered.

Under hospital IRC, stability means that this maximization returns `A` itself.
Supermodularity implies that starting at the doctorwise meet of two stable
assignments also returns that meet. If the maximizer improved on one of the two
assignments for some doctor, taking its meet with that assignment would strictly
lower payoff, while taking their join could not raise payoff above the stable
assignment's. This would contradict supermodularity.

Thus the stable assignments are meet-closed without finiteness. With finite
contracts and substitutable IRC staffing, this supplies the last condition for
exact realization by a substitutable IRC completion.
-/

@[expose] public section

namespace MathEconLib.Matching

open MathEconLib.Choice

variable {S X P : Type*} (seller : X → S) {W : Set S} {C : ChoiceFunction X}
  [∀ i, LinearOrder {x : X // seller x = i}]
  [AddCommMonoid P] [PartialOrder P] [IsOrderedCancelAddMonoid P]

/-- If a supermodular payoff has a strict maximizer on each improvement menu
and the hospital chooses it, stable assignments on the given set of doctors are closed under meet. -/
theorem singleHospitalMarket_infClosed_stable_of_supermodular
    (hCIRC : C.Consistent)
    (u : ContractAssignment seller W → P)
    (hSupermod : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hMax : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    InfClosed {A : ContractAssignment seller W | (singleHospitalMarket seller C).Stable A.terms} := by
  intro A hA B hB
  let M := A ⊓ B
  obtain ⟨Z, hMZ, hCZ, hZmax⟩ := hMax M
  have hStableMax (P : ContractAssignment seller W) (hP : (singleHospitalMarket seller C).Stable P.terms)
      (Q : ContractAssignment seller W) (hPQ : P ≤ Q) : u Q ≤ u P := by
    obtain ⟨H, _, hCH, hHmax⟩ := hMax P
    have hFeas : Set.InjOn seller (C P.improvementMenu \ P.terms) := by
      rw [hCH]
      exact H.injOn_terms.mono Set.sdiff_subset
    have hHP : H = P := ContractAssignment.terms_injective
      (hCH.symm.trans
        ((singleHospitalMarket_stable_terms_iff_of_feasible_new seller hCIRC P hFeas).mp hP))
    subst H
    by_cases hQP : Q = P
    · rw [hQP]
    · exact (hHmax Q hPQ hQP).le
  have hZle (P : ContractAssignment seller W) (hMP : M ≤ P)
      (hP : (singleHospitalMarket seller C).Stable P.terms) : Z ≤ P := by
    by_contra hn
    have hInfNe : Z ⊓ P ≠ Z := fun h ↦ hn (inf_eq_left.mp h)
    have hInf : u (Z ⊓ P) < u Z := hZmax _ (le_inf hMZ hMP) hInfNe
    have hSup : u (Z ⊔ P) ≤ u P := hStableMax P hP _ le_sup_right
    have hsum : u (Z ⊔ P) + u (Z ⊓ P) < u Z + u P :=
      (add_lt_add_of_le_of_lt hSup hInf).trans_eq (add_comm _ _)
    exact (not_lt_of_ge (hSupermod Z P)) hsum
  have hZM : Z = M := le_antisymm (le_inf (hZle A inf_le_left hA) (hZle B inf_le_right hB)) hMZ
  exact singleHospitalMarket_stable_terms_of_eq seller hCIRC M (by rw [hCZ, hZM])

/-- With finite contracts, hospital IRC and substitutable IRC staffing, strict
maximization of a supermodular payoff on each improvement menu gives a substitutable
IRC completion with exactly the original stable set. No feasibility assumption
is needed on the hospital's other menus. -/
theorem singleHospital_exact_whole_stable_set_of_supermodular [Finite X]
    {R : ChoiceFunction S}
    (hHiring : ∀ Y, seller '' C Y = R (seller '' Y))
    (hRSub : R.Substitutable) (hRIRC : R.Consistent) (hCIRC : C.Consistent)
    (u : ContractAssignment seller (R (Set.range seller)) → P)
    (hSupermod : ∀ A B, u A + u B ≤ u (A ⊔ B) + u (A ⊓ B))
    (hMax : ∀ A, ∃ Q, A ≤ Q ∧ C A.improvementMenu = Q.terms ∧
      ∀ B, A ≤ B → B ≠ Q → u B < u Q) :
    ∃ D : ChoiceFunction X, C.IsCompletionOf seller D ∧ D.Substitutable ∧ D.Consistent ∧
      {A | (singleHospitalMarket seller D).Stable A} = {A | (singleHospitalMarket seller C).Stable A} := by
  have hFeas (A : ContractAssignment seller (R (Set.range seller)))
      (_ : (singleHospitalMarket seller C).Stable A.terms) :
      Set.InjOn seller (C A.improvementMenu \ A.terms) := by
    obtain ⟨Q, _, hCQ, _⟩ := hMax A
    rw [hCQ]
    exact Q.injOn_terms.mono Set.sdiff_subset
  exact (singleHospital_exact_whole_stable_set_iff_of_feasible_new hHiring hFeas hRSub hRIRC hCIRC).mpr
    (singleHospitalMarket_infClosed_stable_of_supermodular seller hCIRC u hSupermod hMax)

end MathEconLib.Matching
