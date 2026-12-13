/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.StableSizeBound
public import Mathlib.Tactic.Linarith

/-!
# Equality case of the stable size bound

For a stable outcome `A` and an individually rational outcome `Y` in a
substitutable, size-monotone (law of aggregate demand) contracts market,
`StableSizeBound` proves `|Y| + |A ∩ Y| ≤ 2|A|`.  This file characterizes
equality exactly, in terms of the contracts chosen by buyers and by
sellers from the union menu `A ∪ Y`:

equality holds iff both chosen sets have size exactly `|Y|`, their union
is all of `A ∪ Y`, and their intersection is exactly `A`.

In particular equality forces every contract of `A` to be chosen by
both sides from `A ∪ Y`, every contract of `Y \ A` to be chosen by
exactly one side, and no contract outside `A ∪ Y` to be chosen.
Label: elementary corollary of the size-bound counting (candidate-novel
generalization, priority not refereed; see `StableSizeBound`).
Berge/Topkis formalization is separate in-flight work (fork PRs
#33/#34) and is not duplicated here.
-/

@[expose] public section

namespace MathEconLib.Matching

universe u v w

variable {B : Type u} {S : Type v} {X : Type w}

namespace Market

variable (M : Market B S X)

/-- **Equality characterization for the stable size bound.** -/
theorem ncard_add_ncard_inter_eq_two_mul_ncard_iff_of_stable
    (hsub : M.Substitutable) (hload : M.SizeMonotone)
    {A Y : Set X} (hAfin : A.Finite) (hYfin : Y.Finite)
    (hA : M.Stable A) (hY : M.IndRational Y) :
    Y.ncard + (A ∩ Y).ncard = 2 * A.ncard ↔
      (⋃ b, M.choiceB b (A ∪ Y)).ncard = Y.ncard ∧
      (⋃ s, M.choiceS s (A ∪ Y)).ncard = Y.ncard ∧
      (⋃ b, M.choiceB b (A ∪ Y)) ∪ (⋃ s, M.choiceS s (A ∪ Y)) = A ∪ Y ∧
      (⋃ b, M.choiceB b (A ∪ Y)) ∩ (⋃ s, M.choiceS s (A ∪ Y)) = A := by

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
  constructor
  · intro heq
    have hB : Bstar.ncard = Y.ncard := by omega
    have hS : Sstar.ncard = Y.ncard := by omega
    have hunion_eq : (Bstar ∪ Sstar).ncard = U.ncard := by omega
    have hinter_eq : (Bstar ∩ Sstar).ncard = A.ncard := by omega
    refine ⟨hB, hS, ?_, ?_⟩
    · exact Set.eq_of_subset_of_ncard_le
        (Set.union_subset hBsub hSsub) (by rw [hunion_eq]) hUfin
    · exact Set.eq_of_subset_of_ncard_le hinter (by rw [hinter_eq]) hAfin
  · rintro ⟨hB, hS, hunion_eq, hinter_eq⟩
    have h1 : (Bstar ∪ Sstar).ncard = U.ncard := by rw [hunion_eq]
    have h2 : (Bstar ∩ Sstar).ncard = A.ncard := by rw [hinter_eq]
    omega


end Market

end MathEconLib.Matching
