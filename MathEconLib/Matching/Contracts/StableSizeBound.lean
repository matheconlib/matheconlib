/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.RuralHospitals
public import Mathlib.Tactic.Linarith

/-!
# A size bound for stable outcomes

In a many-to-many matching market with contracts where every agent's choice
function is substitutable and satisfies the law of aggregate demand, a stable
outcome `A` is at least half as large as any finite individually rational
outcome `Y`, in the sharpened form

  `|Y| + |A ∩ Y| ≤ 2 * |A|`.

In particular `|Y| ≤ 2 * |A|`: stability can sacrifice at most half of the
contracts of any individually rational outcome.

## Proof idea

Offer every agent the union menu `A ∪ Y`. By the law of aggregate demand and
individual rationality of `Y`, the contracts chosen by buyers from `A ∪ Y`
number at least `|Y|`, and likewise for sellers. But a contract in `Y \ A`
chosen by both its buyer and its seller from `A ∪ Y` would, by
substitutability, still be chosen by both from the smaller menu `insert z A`,
so it would block `A`. Hence the buyer-chosen and seller-chosen sets overlap
only inside `A`, and counting their union and intersection gives the bound.

## References and status

Gutin, Neary and Yeo, *Note on the size of a stable matching*,
arXiv:2505.24637 (2025), prove the one-to-one case: every stable matching has
at least half as many pairs as the largest individually rational matching.
The contracts statement here, including the intersection refinement, the
tightness example, and the two assumption-dropping families in the test file,
was not found in the matching-with-contracts or matroid-kernel literature in
audits on 2026-12-13 and 2026-12-15 (`docs/EconPriorityAudit.md`); the
many-to-many half-bound for responsive capacity preferences is folk-known
(Chen–Ghosh, IJCAI 2011), and the closest classical relative is the folk
bound that
a maximal common independent set of two matroids has at least half the size
of a maximum one (Korte–Vygen, Proposition 13.26). Label:
candidate-novel generalization, medium-high prior-art risk, priority not
independently refereed.
-/

@[expose] public section

namespace MathEconLib.Matching

universe u v w

variable {B : Type u} {S : Type v} {X : Type w}

namespace Market

variable (M : Market B S X)

/-- **Stable outcomes are at least half as large as individually rational
ones.** Under substitutability and the law of aggregate demand on both sides,
for a stable outcome `A` and a finite individually rational outcome `Y`,

  `|Y| + |A ∩ Y| ≤ 2 * |A|`.

No finiteness of the agent or contract types is assumed, only of the two
outcomes. -/
theorem ncard_add_ncard_inter_le_two_mul_ncard_of_stable
    (hsub : M.Substitutable) (hload : M.SizeMonotone)
    {A Y : Set X} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : M.Stable A) (hY : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard ≤ 2 * A.ncard := by
  classical
  set U : Set X := A ∪ Y with hU
  have hUfin : U.Finite := hAfin.union hYfin
  -- Contracts chosen by some buyer, resp. some seller, from the union menu.
  set Bstar : Set X := ⋃ b, M.choiceB b U with hBstar
  set Sstar : Set X := ⋃ s, M.choiceS s U with hSstar
  have hBsub : Bstar ⊆ U := by
    refine Set.iUnion_subset fun b => ?_
    exact (M.choiceB b).choose_subset U
  have hSsub : Sstar ⊆ U := by
    refine Set.iUnion_subset fun s => ?_
    exact (M.choiceS s).choose_subset U
  have hBfin : Bstar.Finite := hUfin.subset hBsub
  have hSfin : Sstar.Finite := hUfin.subset hSsub
  -- Buyer side: at least `|Y|` contracts are buyer-chosen from `A ∪ Y`.
  have hBcard : Y.ncard ≤ Bstar.ncard := by
    have hmem : ∀ x ∈ U, M.buyer x ∈ hUfin.toFinset.image M.buyer :=
      fun x hx => Finset.mem_image_of_mem _ (hUfin.mem_toFinset.mpr hx)
    rw [M.ncard_eq_sum_buyerSide hYfin _ (fun x hx => hmem x (Or.inr hx)),
      M.ncard_eq_sum_buyerSide hBfin _ (fun x hx => hmem x (hBsub hx))]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : (M.buyerSide b Y).ncard ≤ (M.choiceB b U).ncard := by
      rw [← hY.1 b]
      exact (hload.1 b).ncard_le_of_finite hUfin Set.subset_union_right
    refine h1.trans (Set.ncard_le_ncard ?_ (hBfin.subset (M.buyerSide_subset b Bstar)))
    intro x hx
    exact M.mem_buyerSide.mpr
      ⟨Set.mem_iUnion_of_mem b hx, M.buyer_eq_of_mem hx⟩
  -- Seller side: the mirror count.
  have hScard : Y.ncard ≤ Sstar.ncard := by
    have hmem : ∀ x ∈ U, M.seller x ∈ hUfin.toFinset.image M.seller :=
      fun x hx => Finset.mem_image_of_mem _ (hUfin.mem_toFinset.mpr hx)
    rw [M.ncard_eq_sum_sellerSide hYfin _ (fun x hx => hmem x (Or.inr hx)),
      M.ncard_eq_sum_sellerSide hSfin _ (fun x hx => hmem x (hSsub hx))]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : (M.sellerSide s Y).ncard ≤ (M.choiceS s U).ncard := by
      rw [← hY.2 s]
      exact (hload.2 s).ncard_le_of_finite hUfin Set.subset_union_right
    refine h1.trans (Set.ncard_le_ncard ?_ (hSfin.subset (M.sellerSide_subset s Sstar)))
    intro x hx
    exact M.mem_sellerSide.mpr
      ⟨Set.mem_iUnion_of_mem s hx, M.seller_eq_of_mem hx⟩
  -- A contract chosen by both sides from `A ∪ Y` but outside `A` would block.
  have hinter : Bstar ∩ Sstar ⊆ A := by
    rintro z ⟨hzB, hzS⟩
    by_contra hzA
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hzB
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hzS
    have hbz : M.buyer z = b := M.buyer_eq_of_mem hb
    have hsz : M.seller z = s := M.seller_eq_of_mem hs
    have hsubU : insert z A ⊆ U := by
      refine Set.insert_subset ?_ Set.subset_union_left
      exact hBsub hzB
    have hzB' : z ∈ M.choiceB (M.buyer z) (insert z A) := by
      rw [hbz]
      exact (hsub.1 b).mem_of_subset hsubU hb (Set.mem_insert z A)
    have hzS' : z ∈ M.choiceS (M.seller z) (insert z A) := by
      rw [hsz]
      exact (hsub.2 s).mem_of_subset hsubU hs (Set.mem_insert z A)
    exact hA.2 {z} (M.blocks_singleton_iff.mpr ⟨hzA, hzB', hzS'⟩)
  -- Count union and intersection of the two chosen sets.
  have hunion : (Bstar ∪ Sstar).ncard ≤ U.ncard :=
    Set.ncard_le_ncard (Set.union_subset hBsub hSsub) hUfin
  have hintercard : (Bstar ∩ Sstar).ncard ≤ A.ncard :=
    Set.ncard_le_ncard hinter hAfin
  have hsum : Bstar.ncard + Sstar.ncard
      = (Bstar ∪ Sstar).ncard + (Bstar ∩ Sstar).ncard := by
    rw [← Set.ncard_union_add_ncard_inter Bstar Sstar hBfin hSfin,
      add_comm]
  have hUcard : U.ncard + (A ∩ Y).ncard = A.ncard + Y.ncard :=
    Set.ncard_union_add_ncard_inter A Y hAfin hYfin
  linarith

/-- Corollary: a stable outcome has at least half as many contracts as any
finite individually rational outcome. -/
theorem ncard_le_two_mul_ncard_of_stable
    (hsub : M.Substitutable) (hload : M.SizeMonotone)
    {A Y : Set X} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : M.Stable A) (hY : M.IndRational Y) :
    Y.ncard ≤ 2 * A.ncard := by
  have h := M.ncard_add_ncard_inter_le_two_mul_ncard_of_stable
    hsub hload hAfin hYfin hA hY
  exact (Nat.le_add_right Y.ncard (A ∩ Y).ncard).trans h

end Market

end MathEconLib.Matching
