/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Welfare
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Pareto improvements between two insertions of goods

Fix the bundles for one round of the allocation algorithm. An ownership permutation sends
each agent to a bundle label. An agent points to another owner if her own utility falls
strictly below her threshold for that owner's bundle. Rotating a directed cycle gives each
participant the bundle of her successor.

`paretoImprovement_and_rotation_bound` proves the rotation part of Lemma 3: each step
is a Pareto improvement, and at most `n * (n - 1)` steps fit in one round. Count observer–bundle
pairs, not edges between owners: a change of owner does not affect a bundle’s threshold.

The paper uses a common ranking and `14/15 ≤ β ≤ 1`. Only nonnegative values and the upper
bound on `β` enter this part. The argument does not inspect disjointness or coverage of the
fixed bundles. It does not prove initialization, the insertion invariants, the PMMS or EFX
guarantees, or a running time for the full algorithm.

## References

Yuanhongde Wang (2026), *A Polynomial-Time 5/6-EPMMS Algorithm and Improved Simultaneous
PMMS–EFX Guarantees*, Lemma 3, [preprint](https://doi.org/10.5281/zenodo.24930288).
Adapted from the existing Lean proofs of `rotated_values`, `fewer_debts` and `rotation_bound`
in `lean/EndToEnd.lean` ([source](https://github.com/zianyan233/epmms-fair-allocation),
revision `74394b75387477a6dbdc4eb9727b6634d75142ad`).
Ordinary envy-cycle elimination predates this threshold rule; see Lipton, Markakis,
Mossel and Saberi (2004), *On Approximately Fair Allocations of Indivisible Goods*.
-/

namespace MathEconLib.Welfare.Examples.ThresholdRotations

open Preferences Finset

variable {I : Type*} [Fintype I]

/-- The second coordinate is a fixed label, even when its owner changes. -/
private noncomputable def unmet (u T : I → I → ℝ) (π : Equiv.Perm I) : Finset (I × I) :=
  univ.filter fun p ↦ u p.1 (π p.1) < T p.1 p.2

private theorem unmet_bound (u T : I → I → ℝ) (cap : ∀ i b, T i b ≤ u i b)
    (π : Equiv.Perm I) :
    (unmet u T π).card ≤ Fintype.card I * (Fintype.card I - 1) := by
  classical
  let own := univ.image fun i ↦ (i, π i)
  have size : own.card = Fintype.card I := by
    unfold own
    rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_univ]
  have sub : unmet u T π ⊆ ownᶜ := by
    intro p hp
    apply mem_compl.mpr
    intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (cap i (π i)).not_gt (mem_filter.mp hp).2
  simpa only [card_compl, Fintype.card_prod, size, Nat.mul_sub, Nat.mul_one] using
    card_le_card sub

private theorem rotation_step (u T : I → I → ℝ) (cap : ∀ i b, T i b ≤ u i b)
    (π σ : Equiv.Perm I) (cycle : σ.IsCycle)
    (edge : ∀ i, σ i ≠ i → u i (π i) < T i (π (σ i))) :
    ParetoImprovement (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i)))
      π (σ.trans π) ∧ (unmet u T (σ.trans π)).card < (unmet u T π).card := by
  obtain ⟨j, hj, _⟩ := cycle
  have gain (i : I) (hi : σ i ≠ i) : u i (π i) < u i (π (σ i)) :=
    (edge i hi).trans_le (cap i _)
  have better : ParetoImprovement
      (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i))) π (σ.trans π) := by
    apply (paretoImprovement_iff_lt (fun _ ↦ Preference.isRepresentedBy_ofUtility _)).2
    refine Pi.lt_def.mpr ⟨?_, j, gain j hj⟩
    intro i
    change u i (π i) ≤ u i (π (σ i))
    by_cases hi : σ i = i
    · rw [hi]
    · exact (gain i hi).le
  refine ⟨better, card_lt_card ?_⟩
  -- Unanimous weak preference rules out new unmet thresholds.
  have sub : unmet u T (σ.trans π) ⊆ unmet u T π := by
    intro p hp
    have weak : u p.1 (π p.1) ≤ u p.1 (π (σ p.1)) := better.1 p.1
    exact mem_filter.mpr ⟨mem_univ _, weak.trans_lt (mem_filter.mp hp).2⟩
  -- The threshold for the bundle received by j is no longer unmet.
  apply (ssubset_iff_of_subset sub).mpr
  refine ⟨(j, π (σ j)), mem_filter.mpr ⟨mem_univ _, edge j hj⟩, ?_⟩
  exact fun h ↦ (cap j _).not_gt (mem_filter.mp h).2

/-- In a run of `t` threshold cycles on fixed bundles `B`, each reassignment improves
welfare in the Pareto sense and the number of rotations is bounded independently of the
number of goods. Only the prefix through time `t` of the ownership path `π` matters. -/
public theorem paretoImprovement_and_rotation_bound {G : Type*}
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (B : I → Finset G) {β : ℝ} (hβ : β ≤ 1) (π : ℕ → Equiv.Perm I) (t : ℕ) :
    let u := fun i b ↦ ∑ g ∈ B b, v i g
    let least := fun i b ↦ if h : (B b).Nonempty then (B b).inf' h (v i) else 0
    let T := fun i b ↦ max (β * u i b) (min (u i b) (5 / 7 * (u i b + least i b)))
    (∀ k < t, ∃ σ : Equiv.Perm I, σ.IsCycle ∧ π (k + 1) = σ.trans (π k) ∧
      ∀ i, σ i ≠ i → u i (π k i) < T i (π k (σ i))) →
    (∀ k < t, ParetoImprovement
      (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i))) (π k) (π (k + 1))) ∧
    t ≤ Fintype.card I * (Fintype.card I - 1) := by
  intro u least T run
  have cap (i b : I) : T i b ≤ u i b := by
    have hn : 0 ≤ u i b := sum_nonneg fun g _ ↦ hv i g
    exact max_le (mul_le_of_le_one_left hn hβ) (min_le_left _ _)
  have step (k : ℕ) (hk : k < t) : ParetoImprovement
      (fun i ↦ Preference.ofUtility (fun ρ : Equiv.Perm I ↦ u i (ρ i))) (π k) (π (k + 1)) ∧
      (unmet u T (π (k + 1))).card < (unmet u T (π k)).card := by
    obtain ⟨σ, cycle, next, edge⟩ := run k hk
    rw [next]
    exact rotation_step u T cap _ σ cycle edge
  refine ⟨fun k hk ↦ (step k hk).1, ?_⟩
  have budget (k : ℕ) (hk : k ≤ t) :
      k + (unmet u T (π k)).card ≤ (unmet u T (π 0)).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have drop := (step k hk).2
      have prev := ih (Nat.le_of_succ_le hk)
      omega
  exact (Nat.le_add_right _ _).trans ((budget t le_rfl).trans (unmet_bound u T cap _))

end MathEconLib.Welfare.Examples.ThresholdRotations
