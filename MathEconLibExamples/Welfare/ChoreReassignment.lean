/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Welfare
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Preorder.Finite

/-!
# Reassigning three agents' bundles of chores

Assume an initial assignment is envy-free up to any chore (EFX): removing any one chore
from an agent's own bundle leaves it no costlier to that agent than any other bundle.
We keep the bundles intact. Among EFX reassignments, Pareto efficiency rules out a trade
in which each mover gets a cheapest bundle and someone gains strictly. With three agents
this gives a recipient who envies nobody and rules out a strict top-choice swap between
the other two. The conclusion concerns strict first choices, not arbitrary envy cycles.

## References

Yuanhongde Wang (2026), *Existence of EFX Allocations for Three Agents and Nine Additive
Chores: A Dual-Certified, Lean-Formalized Proof*, Definition 2.1 and Lemma 2.2.
[DOI](https://doi.org/10.5281/zenodo.25028352).
[Source](https://github.com/zianyan233/chores-efx-3agent), revision
`002d4b815d67694e421d211cd4503da9b6e6d097`, `EFX.efx_acyclic_envy`.

The paper's proof mentions minimizing cost over all six permutations. As in the source
Lean proof, we restrict the feasible set to permutations preserving EFX. We select a
maximal element of the unanimous preference there instead of minimizing total cost.
This is the step before shared-cheapest-chore insertion, not an existence proof for
nine chores.
-/

open MathEconLib.Preferences

namespace MathEconLib.Welfare.Examples.ChoreReassignment

private theorem three_agents :
    ∀ p q r i : Fin 3, p ≠ q → p ≠ r → q ≠ r → i = p ∨ i = q ∨ i = r := by
  decide

/-- Rows are evaluators and columns are current holders. A top-choice trade may leave
some agents in place. If none can improve, at least one agent already holds a minimum. -/
private theorem envyFree_of_no_top_trade (d : Fin 3 → Fin 3 → ℚ)
    (stop : ∀ τ : Equiv.Perm (Fin 3), (∀ i, τ i ≠ i → ∀ j, d i (τ i) ≤ d i j) →
      ∀ i, d i i ≤ d i (τ i)) :
    ∃ r, (∀ j, d r r ≤ d r j) ∧
      ∀ p q, p ≠ q → p ≠ r → q ≠ r →
        ¬ (d p q < min (d p r) (d p p) ∧ d q p < min (d q r) (d q q)) := by
  have noSwap (p q : Fin 3) (hp : ∀ j, d p q ≤ d p j) (hq : ∀ j, d q p ≤ d q j) :
      d p p ≤ d p q := by
    have h := stop (Equiv.swap p q) (by
      intro i hi
      rcases Equiv.eq_or_eq_of_swap_apply_ne_self hi with rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact hp
      · rw [Equiv.swap_apply_right]
        exact hq) p
    rwa [Equiv.swap_apply_left] at h
  have sink : ∃ r, ∀ j, d r r ≤ d r j := by
    have best (i : Fin 3) : ∃ k, ∀ j, d i k ≤ d i j := by
      obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (d i) Finset.univ_nonempty
      exact ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩
    choose f hf using best
    by_contra h
    have moves (i : Fin 3) : f i ≠ i := by
      intro hi
      have hi' := hf i
      rw [hi] at hi'
      exact h ⟨i, hi'⟩
    have noReturn (i : Fin 3) : f (f i) ≠ i := by
      intro hi
      have hi' := hf (f i)
      rw [hi] at hi'
      exact h ⟨i, fun j ↦ (noSwap i (f i) (hf i) hi').trans (hf i j)⟩
    -- If two agents point to the same third agent, that agent must point back to one.
    have hinj : Function.Injective f := by
      intro p q he
      by_contra hpq
      have hq : q ≠ f p := by rw [he]; exact (moves q).symm
      rcases three_agents p q (f p) (f (f p)) hpq (moves p).symm hq with e | e | e
      · exact noReturn p e
      · rw [he] at e
        exact noReturn q e
      · exact moves (f p) e
    let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    exact h ⟨0, fun j ↦ (stop τ (fun i _ ↦ hf i) 0).trans (hf 0 j)⟩
  obtain ⟨r, hr⟩ := sink
  refine ⟨r, hr, ?_⟩
  rintro p q hpq hpr hqr ⟨hp, hq⟩
  obtain ⟨hpr', hpp⟩ := lt_min_iff.mp hp
  obtain ⟨hqr', hqq⟩ := lt_min_iff.mp hq
  apply hpp.not_ge
  apply noSwap
  · intro j
    rcases three_agents p q r j hpq hpr hqr with rfl | rfl | rfl
    · exact hpp.le
    · exact le_rfl
    · exact hpr'.le
  · intro j
    rcases three_agents p q r j hpq hpr hqr with rfl | rfl | rfl
    · exact le_rfl
    · exact hqq.le
    · exact hqr'.le

/-- For nonnegative additive costs, any EFX assignment to three agents has an EFX
reassignment with an envy-free agent and no strict mutual first choices among the others.
Agent `i` gets the original bundle labelled `π i`. Efficiency includes feasibility and is
relative only to EFX permutations of these bundles, not all assignments of the chores. -/
public theorem exists_paretoEfficient_efx_reassignment {m : ℕ}
    (c : Fin 3 → Fin m → ℚ) (hc : ∀ i g, 0 ≤ c i g) (a : Fin m → Fin 3) :
    let bundle := fun j ↦ Finset.univ.filter fun g ↦ a g = j
    let cost := fun i j ↦ ∑ g ∈ bundle j, c i g
    let efx := fun π : Equiv.Perm (Fin 3) ↦
      ∀ i j, ∀ g ∈ bundle (π i), ∑ t ∈ (bundle (π i)).erase g, c i t ≤ cost i j
    let pref := fun i ↦ Preference.ofUtility fun π : Equiv.Perm (Fin 3) ↦ -cost i (π i)
    efx (Equiv.refl _) → ∃ π, IsParetoEfficient pref {σ | efx σ} π ∧
      ∃ r, (∀ j, cost r (π r) ≤ cost r (π j)) ∧
        ∀ p q, p ≠ q → p ≠ r → q ≠ r →
          ¬ (cost p (π q) < min (cost p (π r)) (cost p (π p)) ∧
             cost q (π p) < min (cost q (π r)) (cost q (π q))) := by
  intro bundle cost efx pref ha
  let F := {σ | efx σ}
  have hF : F.Nonempty := ⟨Equiv.refl _, ha⟩
  have existsEfficient : ∃ π, IsParetoEfficient pref F π := by
    let _ := (unanimousPreference pref).toPreorder
    exact (Set.toFinite F).exists_maximal hF
  obtain ⟨π, hπ⟩ := existsEfficient
  refine ⟨π, hπ, envyFree_of_no_top_trade (fun i j ↦ cost i (π j)) ?_⟩
  intro τ htop i
  obtain ⟨hfair, hstop⟩ := (isParetoEfficient_iff pref F π).mp hπ
  -- A fixed agent faces the same set of bundles. A mover gets a cheapest one,
  -- and removing any of its chores can only lower the cost.
  have hnew : efx (τ.trans π) := by
    intro k j g hg
    change g ∈ bundle (π (τ k)) at hg
    change ∑ t ∈ (bundle (π (τ k))).erase g, c k t ≤ cost k j
    by_cases hk : τ k = k
    · rw [hk] at hg ⊢
      exact hfair k j g hg
    · obtain ⟨l, rfl⟩ := π.surjective j
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun t _ _ ↦ hc k t)) (htop k hk l)
  by_contra! hi
  apply hstop (τ.trans π) hnew
  apply (paretoImprovement_iff_lt (fun k ↦
    Preference.isRepresentedBy_ofUtility (fun σ : Equiv.Perm (Fin 3) ↦ -cost k (σ k)))).mpr
  refine Pi.lt_def.mpr ⟨?_, i, neg_lt_neg hi⟩
  intro k
  apply neg_le_neg
  change cost k (π (τ k)) ≤ cost k (π k)
  by_cases hk : τ k = k
  · rw [hk]
  · exact htop k hk k

end MathEconLib.Welfare.Examples.ChoreReassignment
