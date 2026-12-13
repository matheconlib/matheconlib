/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
import MathEconLib.Matching.Contracts.Basic
import Mathlib.Data.Set.Card

/-! A local capacity theorem: a singleton refusal can spend only that
agent's own nonshared incumbent contracts. -/

open MathEconLib.Choice

namespace MathEconLib.Matching.ContractCharges
universe u
variable {C : Type u}

/-- One agent's singleton refusals from an individually feasible comparison
can be assigned injectively to her incumbent contracts absent from the comparison. -/
theorem rejection_capacity (ch : ChoiceFunction C) (hsub : ch.Substitutable)
    (hload : ch.SizeMonotone) {A B R : Set C}
    (hA : A.Finite) (hB : B.Finite) (hIR : B ⊆ ch B)
    (hR : R ⊆ B \ A) (hRej : ∀ c ∈ R, c ∉ ch (insert c A)) :
    R.ncard ≤ (A \ B).ncard := by
  let I := A ∩ B
  let U := A ∪ R
  let V := I ∪ R
  have hRf : R.Finite := hB.subset (fun _ h => (hR h).1)
  have hUf : U.Finite := hA.union hRf
  have hVB : V ⊆ B := Set.union_subset Set.inter_subset_right (fun _ h => (hR h).1)
  have hVU : V ⊆ U := Set.union_subset_union Set.inter_subset_left (fun _ h => h)
  have hVch : ch V = V := by
    apply Set.Subset.antisymm (ch.choose_subset V)
    intro c hc
    apply ((ChoiceFunction.substitutable_iff_chernoff (C:=ch)).mp hsub) hVB
    exact ⟨hIR (hVB hc),hc⟩
  have hUh : ch U ⊆ A := by
    intro c hc
    rcases ch.choose_subset U hc with h|h
    · exact h
    · have he : insert c U = U := Set.insert_eq_of_mem (Or.inr h)
      have hn := hsub (show A ⊆ U from Set.subset_union_left) (hRej _ h)
      rw [he] at hn
      exact (hn hc).elim
  have hD : Disjoint I R := Set.disjoint_left.mpr (fun {_} hI h' => (hR h').2 hI.1)
  have he := Set.ncard_union_eq hD (hA.subset Set.inter_subset_left) hRf
  have hh := hload.ncard_le_of_finite hUf hVU
  rw [hVch] at hh
  have hb := Set.ncard_le_ncard hUh hA
  have hI : I ⊆ A := Set.inter_subset_left
  have hswap : A \ B = A \ I := by
    ext c
    simp [I]
  rw [hswap,Set.ncard_sdiff hI (hA.subset hI)]
  change V.ncard = I.ncard + R.ncard at he
  omega

/-- The budget is constructive at the finite-set level: there is an injection
from rejected new contracts to nonshared old contracts. -/
theorem rejection_embedding (ch : ChoiceFunction C) (hsub : ch.Substitutable)
    (hload : ch.SizeMonotone) {A B R : Set C}
    (hA : A.Finite) (hB : B.Finite) (hIR : B ⊆ ch B)
    (hR : R ⊆ B \ A) (hRej : ∀ c ∈ R, c ∉ ch (insert c A)) :
    Nonempty ((↑R) ↪ (↑(A \ B))) := by
  classical
  let := (hB.subset (fun _ h => (hR h).1)).fintype
  let := (hA.subset (Set.sdiff_subset : A \ B ⊆ A)).fintype
  apply Function.Embedding.nonempty_iff_card_le.mpr
  rw [← Set.toFinset_card,← Set.toFinset_card]
  simpa only [← Set.ncard_eq_toFinset_card'] using rejection_capacity ch hsub hload hA hB hIR hR hRej

/-- Version with an explicit support restriction and a common menu for all agents. -/
theorem rejection_capacity_on_support (ch : ChoiceFunction C) (hsub : ch.Substitutable)
    (hload : ch.SizeMonotone) {A B R K : Set C}
    (hSupport : ∀ U, ch U ⊆ K)
    (hA : A.Finite) (hB : B.Finite) (hIR : B ⊆ ch B)
    (hR : R ⊆ B \ A) (hRej : ∀ c ∈ R, c ∉ ch (insert c A)) :
    R.ncard ≤ ((A ∩ K) \ B).ncard := by
  let I := (A ∩ K) ∩ B
  let U := A ∪ R
  let V := I ∪ R
  have hRf : R.Finite := hB.subset (fun _ h => (hR h).1)
  have hUf : U.Finite := hA.union hRf
  have hVB : V ⊆ B := Set.union_subset Set.inter_subset_right (fun _ h => (hR h).1)
  have hVU : V ⊆ U := Set.union_subset_union
    (Set.inter_subset_left.trans Set.inter_subset_left) (fun _ h => h)
  have hVch : ch V = V := by
    apply Set.Subset.antisymm (ch.choose_subset V)
    intro c hc
    apply ((ChoiceFunction.substitutable_iff_chernoff (C:=ch)).mp hsub) hVB
    exact ⟨hIR (hVB hc),hc⟩
  have hUh : ch U ⊆ A ∩ K := by
    intro c hc
    rcases ch.choose_subset U hc with h|h
    · exact ⟨h,hSupport _ hc⟩
    · have he : insert c U = U := Set.insert_eq_of_mem (Or.inr h)
      have hn := hsub (show A ⊆ U from Set.subset_union_left) (hRej _ h)
      rw [he] at hn
      exact (hn hc).elim
  have hD : Disjoint I R := Set.disjoint_left.mpr (fun {_} hI h' => (hR h').2 hI.1.1)
  have hAF := hA.subset (Set.inter_subset_left : A ∩ K ⊆ A)
  have he := Set.ncard_union_eq hD (hAF.subset Set.inter_subset_left) hRf
  have hh := hload.ncard_le_of_finite hUf hVU
  rw [hVch] at hh
  have hb := Set.ncard_le_ncard hUh hAF
  have hI : I ⊆ A ∩ K := Set.inter_subset_left
  have hswap : (A ∩ K) \ B = (A ∩ K) \ I := by
    ext c
    simp [I]
  rw [hswap,Set.ncard_sdiff hI (hAF.subset hI)]
  change V.ncard = I.ncard + R.ncard at he
  omega

end MathEconLib.Matching.ContractCharges

#print axioms MathEconLib.Matching.ContractCharges.rejection_capacity
#print axioms MathEconLib.Matching.ContractCharges.rejection_embedding

namespace MathEconLib.Matching.Market
universe u v w
variable {B : Type u} {S : Type v} {C : Type w}

theorem buyer_refusal_capacity (M : Market B S C) (b : B) {X Y R : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone)
    (hR : R ⊆ M.buyerSide b Y \ X)
    (hRej : ∀ c ∈ R, c ∉ M.choiceB b (insert c X)) :
    R.ncard ≤ (M.buyerSide b X \ M.buyerSide b Y).ncard := by
  have hbir : M.buyerSide b Y ⊆ M.choiceB b (M.buyerSide b Y) := by
    intro c hc
    apply ((ChoiceFunction.substitutable_iff_chernoff (C:=M.choiceB b)).mp (hsub.1 b))
      (show M.buyerSide b Y ⊆ Y from fun _ hx => hx.1)
    exact ⟨(hir.1 b).symm ▸ hc,hc⟩
  exact ContractCharges.rejection_capacity_on_support (M.choiceB b) (hsub.1 b) (hload.1 b)
    (K := {c | M.buyer c=b}) (fun _ _ hc => M.buyer_eq_of_mem hc)
    hX (hY.subset fun _ hc => hc.1) hbir hR hRej

theorem seller_refusal_capacity (M : Market B S C) (s : S) {X Y R : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone)
    (hR : R ⊆ M.sellerSide s Y \ X)
    (hRej : ∀ c ∈ R, c ∉ M.choiceS s (insert c X)) :
    R.ncard ≤ (M.sellerSide s X \ M.sellerSide s Y).ncard := by
  have hsir : M.sellerSide s Y ⊆ M.choiceS s (M.sellerSide s Y) := by
    intro c hc
    apply ((ChoiceFunction.substitutable_iff_chernoff (C:=M.choiceS s)).mp (hsub.2 s))
      (show M.sellerSide s Y ⊆ Y from fun _ hx => hx.1)
    exact ⟨(hir.2 s).symm ▸ hc,hc⟩
  exact ContractCharges.rejection_capacity_on_support (M.choiceS s) (hsub.2 s) (hload.2 s)
    (K := {c | M.seller c=s}) (fun _ _ hc => M.seller_eq_of_mem hc)
    hX (hY.subset fun _ hc => hc.1) hsir hR hRej

/-- Every new comparison contract can be charged to an endpoint that
refuses it in the singleton menu; each endpoint's full refusal set fits
inside its own nonshared incumbent contracts. -/
theorem stable_refusal_cover (M : Market B S C) {X Y : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hs : M.Stable X) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone) :
    (∀ c ∈ Y \ X, c ∉ M.choiceB (M.buyer c) (insert c X) ∨
      c ∉ M.choiceS (M.seller c) (insert c X)) ∧
    (∀ b, ({c ∈ M.buyerSide b Y \ X | c ∉ M.choiceB b (insert c X)} : Set C).ncard ≤
      (M.buyerSide b X \ M.buyerSide b Y).ncard) ∧
    (∀ s, ({c ∈ M.sellerSide s Y \ X | c ∉ M.choiceS s (insert c X)} : Set C).ncard ≤
      (M.sellerSide s X \ M.sellerSide s Y).ncard) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro c hc
    by_contra! h
    exact hs.2 {c} (M.blocks_singleton_iff.mpr ⟨hc.2,h.1,h.2⟩)
  · intro b
    exact M.buyer_refusal_capacity b hX hY hir hsub hload (fun _ h => h.1) (fun _ h => h.2)
  · intro s
    exact M.seller_refusal_capacity s hX hY hir hsub hload (fun _ h => h.1) (fun _ h => h.2)

end MathEconLib.Matching.Market

#print axioms MathEconLib.Matching.ContractCharges.rejection_capacity_on_support
#print axioms MathEconLib.Matching.Market.buyer_refusal_capacity
#print axioms MathEconLib.Matching.Market.seller_refusal_capacity

#print axioms MathEconLib.Matching.Market.stable_refusal_cover
