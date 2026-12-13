/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (with AI assistance)
-/
import StableContractSlack
import MathEconLib.Matching.Contracts.Basic
import MathEconLib.ForMathlib.Data.SetFiber

/-! The signed accounting theorem on the public MathEconLib contracts API. -/

open scoped BigOperators
open MathEconLib.Choice

namespace MathEconLib.Matching.Market

universe u v w
variable {B : Type u} {S : Type v} {C : Type w}

/-- Contracts accepted by the buyer who is party to them. -/
def acceptedByBuyers (M : Market B S C) (A : Set C) : Set C :=
  {c | c ∈ M.choiceB (M.buyer c) A}

/-- Contracts accepted by the seller who is party to them. -/
def acceptedBySellers (M : Market B S C) (A : Set C) : Set C :=
  {c | c ∈ M.choiceS (M.seller c) A}

private theorem accepted_demand {I : Type*} (f : C → I) (ch : I → ChoiceFunction C)
    (hsupport : ∀ i A c, c ∈ ch i A → f c = i)
    (hload : ∀ i, (ch i).SizeMonotone)
    {Y T : Set C} (hT : T.Finite) (hY : Y ⊆ T)
    (hIR : ∀ i, ch i Y = {c ∈ Y | f c = i}) :
    Y.ncard ≤ ({c | c ∈ ch (f c) T} : Set C).ncard := by
  classical
  let P : Set C := {c | c ∈ ch (f c) T}
  have hp : P ⊆ T := fun c h => (ch (f c)).choose_subset T h
  let ids := hT.toFinset.image f
  have hf : ∀ c ∈ T, f c ∈ ids :=
    fun c hc => Finset.mem_image_of_mem _ (hT.mem_toFinset.mpr hc)
  have hy := (hT.subset hY).ncard_eq_sum_ncard_fiber f ids (fun c hc => hf c (hY hc))
  change Y.ncard ≤ P.ncard
  rw [hy,(hT.subset hp).ncard_eq_sum_ncard_fiber f ids (fun c hc => hf c (hp hc))]
  apply Finset.sum_le_sum
  intro i _
  have hi : ({c ∈ P | f c = i} : Set C) = ch i T := by
    ext c
    change (c ∈ ch (f c) T ∧ f c=i) ↔ c ∈ ch i T
    constructor
    · rintro ⟨hc,he⟩; rwa [he] at hc
    · intro hc
      have he := hsupport i T c hc
      exact ⟨by rw [he]; exact hc,he⟩
  rw [hi,← hIR i]
  exact (hload i).ncard_le_of_finite hT hY

private theorem no_joint_new (M : Market B S C) {X Y : Set C}
    (hsub : M.Substitutable) (hno : ∀ c, ¬ M.Blocks X {c}) :
    (M.acceptedByBuyers (X ∪ Y) ∩ M.acceptedBySellers (X ∪ Y)) \ X = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro c ⟨⟨hB,hS⟩,hx⟩
  have hc : c ∈ X ∪ Y := (M.choiceB (M.buyer c)).choose_subset _ hB
  have he : insert c (X ∪ Y) = X ∪ Y := Set.insert_eq_of_mem hc
  have hb : c ∈ M.choiceB (M.buyer c) (insert c X) := by
    by_contra hn
    have h := hsub.1 (M.buyer c) (show X ⊆ X ∪ Y from Set.subset_union_left) hn
    rw [he] at h
    exact h hB
  have hs : c ∈ M.choiceS (M.seller c) (insert c X) := by
    by_contra hn
    have h := hsub.2 (M.seller c) (show X ⊆ X ∪ Y from Set.subset_union_left) hn
    rw [he] at h
    exact h hS
  exact hno c (M.blocks_singleton_iff.mpr ⟨hx,hb,hs⟩)

/-- Exact nonnegative decomposition for a stable outcome and any finite
individually rational comparison. The result is about contracts, not utility. -/
theorem stable_contract_slack (M : Market B S C) {X Y : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hs : M.Stable X) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone) :
    let P := M.acceptedByBuyers (X ∪ Y)
    let Q := M.acceptedBySellers (X ∪ Y)
    2 * X.ncard = Y.ncard + (X ∩ Y).ncard + ((Y \ X) \ (P ∪ Q)).ncard +
      (X \ P).ncard + (X \ Q).ncard + (P.ncard-Y.ncard) + (Q.ncard-Y.ncard) := by
  dsimp only
  apply ContractSlack.nonnegative_balance X Y _ _ hX hY
    (fun c h => (M.choiceB (M.buyer c)).choose_subset _ h)
    (fun c h => (M.choiceS (M.seller c)).choose_subset _ h)
  · exact accepted_demand M.buyer M.choiceB
      (fun _ _ _ h => M.buyer_eq_of_mem h) hload.1 (hX.union hY) Set.subset_union_right hir.1
  · exact accepted_demand M.seller M.choiceS
      (fun _ _ _ h => M.seller_eq_of_mem h) hload.2 (hX.union hY) Set.subset_union_right hir.2
  · exact no_joint_new M hsub (fun c => hs.2 {c})

/-- The overlap extension of the one-to-one size inequality. -/
theorem stable_contract_overlap_bound (M : Market B S C) {X Y : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hs : M.Stable X) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone) :
    Y.ncard + (X ∩ Y).ncard ≤ 2 * X.ncard := by
  have h := M.stable_contract_slack hX hY hs hir hsub hload
  dsimp only at h
  omega

/-- Exact equality test on the market carrier, without requiring finite agent types. -/
theorem stable_contract_overlap_eq_iff (M : Market B S C) {X Y : Set C}
    (hX : X.Finite) (hY : Y.Finite) (hs : M.Stable X) (hir : M.IndRational Y)
    (hsub : M.Substitutable) (hload : M.SizeMonotone) :
    let P := M.acceptedByBuyers (X ∪ Y)
    let Q := M.acceptedBySellers (X ∪ Y)
    Y.ncard + (X ∩ Y).ncard = 2 * X.ncard ↔
      ((Y \ X) \ (P ∪ Q)) = ∅ ∧ X ⊆ P ∧ X ⊆ Q ∧
      P.ncard = Y.ncard ∧ Q.ncard = Y.ncard := by
  dsimp only
  apply ContractSlack.equality_iff X Y _ _ hX hY
    (fun c h => (M.choiceB (M.buyer c)).choose_subset _ h)
    (fun c h => (M.choiceS (M.seller c)).choose_subset _ h)
  · exact accepted_demand M.buyer M.choiceB
      (fun _ _ _ h => M.buyer_eq_of_mem h) hload.1 (hX.union hY) Set.subset_union_right hir.1
  · exact accepted_demand M.seller M.choiceS
      (fun _ _ _ h => M.seller_eq_of_mem h) hload.2 (hX.union hY) Set.subset_union_right hir.2
  · exact no_joint_new M hsub (fun c => hs.2 {c})

end MathEconLib.Matching.Market

#print axioms MathEconLib.Matching.Market.stable_contract_slack
#print axioms MathEconLib.Matching.Market.stable_contract_overlap_bound

#print axioms MathEconLib.Matching.Market.stable_contract_overlap_eq_iff
