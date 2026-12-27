/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Matching.Contracts.GroupStrategyProofness
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Seller reports realizing a target contracts outcome

Fix contract endpoints and buyer choices. Each seller reports the contracts assigned to them in
the target above the outside option and all other contracts below it. For a many-to-one feasible
target, each seller reports at most one acceptable contract. Their choice from any menu is the
intersection of the menu with their part of the target. If buyers choose their parts of the target
from the target menu, the target is the unique stable outcome under these reports.

## Main statements

* `Market.targetSellerReports_lt_none_some_iff` characterizes reported acceptability.
* `Market.choiceS_withTargetSellerReports` computes each seller's reported choice.
* `Market.stable_withTargetSellerReports_iff` gives unique reported stability.

## References

John William Hatfield and Paul R. Milgrom, *Matching with contracts*, American Economic Review
**95**(4) (2005), 913–935, Theorem 10. https://doi.org/10.1257/0002828054825466

John William Hatfield and Fuhito Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory **145**(5) (2010), 1704–1723, Corollary 2, p. 1720.
https://doi.org/10.1016/j.jet.2010.01.007

The construction uses the singleton acceptable report from the proof of Theorem 10 and the
simultaneous reports realizing a target in the proof of Corollary 2.
-/

public section

namespace MathEconLib.Matching.Market

open MathEconLib.Choice

variable {B S X : Type*}

private noncomputable def targetOptionRank {α : Type*} (A : Set α) : Option α → ℕ :=
  open Classical in fun
    | none => 1
    | some x => if x ∈ A then 2 else 0

@[instance_reducible]
private noncomputable def rankOrder {α : Type*} (rank : α → ℕ) : LinearOrder α := by
  classical
  letI := linearOrderOfSTO (WellOrderingRel : α → α → Prop)
  exact LinearOrder.lift' (fun x ↦ toLex (rank x, x))
    (fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h)

private theorem rankOrder_lt_of_lt {α : Type*} (rank : α → ℕ) {x y : α}
    (h : rank x < rank y) : (rankOrder rank).lt x y := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : α → α → Prop)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Strict seller reports accepting exactly the seller's own contracts in the target `A`.
For a many-to-one feasible target, a seller reports her assigned contract first, then the outside
option, and an unmatched seller reports the outside option first. -/
@[instance_reducible]
noncomputable def targetSellerReports (seller : X → S) (A : Set X) :
    SellerPreferenceProfile seller :=
  fun s ↦ rankOrder (targetOptionRank ((Subtype.val : {x : X // seller x = s} → X) ⁻¹' A))

/-- A contract is strictly above the outside option in its seller's target report exactly when it
belongs to the target. -/
theorem targetSellerReports_lt_none_some_iff (seller : X → S) (A : Set X) {s : S}
    (x : {x : X // seller x = s}) :
    (targetSellerReports seller A s).lt none (some x) ↔ (x : X) ∈ A := by
  classical
  constructor
  · intro h
    by_contra hx
    have hreverse : (targetSellerReports seller A s).lt (some x) none :=
      rankOrder_lt_of_lt _ (by simp [targetOptionRank, hx])
    exact @lt_asymm _ (targetSellerReports seller A s).toPreorder _ _ h hreverse
  · intro hx
    exact rankOrder_lt_of_lt _ (by simp [targetOptionRank, hx])

variable (M : Market B S X)

/-- The market with the same endpoints and buyer choices as `M`, and seller choices induced by
the target reports for `A`. -/
@[expose] noncomputable def withTargetSellerReports (A : Set X) : Market B S X :=
  ofSellerPreferences M.buyer M.seller M.choiceB M.buyer_eq_of_mem (targetSellerReports M.seller A)

/-- With a feasible target, the reported choice from `Y` is the seller's part of the target that
is available in `Y`. -/
theorem choiceS_withTargetSellerReports {A : Set X} (hA : M.ManyToOneFeasible A)
    (s : S) (Y : Set X) :
    (M.withTargetSellerReports A).choiceS s Y = Y ∩ M.sellerSide s A := by
  let pref := targetSellerReports M.seller A s
  let e := Function.Embedding.subtype (fun x : X ↦ M.seller x = s)
  ext x
  change x ∈ (ChoiceFunction.ofOptionLinearOrder pref).map e Y ↔ _
  rw [ChoiceFunction.mem_map_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyY, hnone, _⟩ := (ChoiceFunction.mem_ofOptionLinearOrder pref).mp hy
    have hyAbove :=
      @lt_of_le_of_ne _ pref.toPartialOrder _ _ hnone (Ne.symm (Option.some_ne_none y))
    exact ⟨hyY, (targetSellerReports_lt_none_some_iff M.seller A y).mp hyAbove, y.property⟩
  · rintro ⟨hxY, hxA, hxs⟩
    let y : {x : X // M.seller x = s} := ⟨x, hxs⟩
    have hyAbove := (targetSellerReports_lt_none_some_iff M.seller A y).mpr hxA
    have hnone := @le_of_lt _ pref.toPreorder _ _ hyAbove
    refine ⟨y, (ChoiceFunction.mem_ofOptionLinearOrder pref).mpr ⟨hxY, hnone, ?_⟩, rfl⟩
    intro z _
    by_cases hzA : (z : X) ∈ A
    · have hzy : z = y := Subtype.ext (hA hzA hxA (z.property.trans hxs.symm))
      simpa only [hzy] using @le_refl _ pref.toPreorder (some y)
    · have hzBelow : ¬ pref.lt none (some z) :=
        mt (targetSellerReports_lt_none_some_iff M.seller A z).mp hzA
      exact @le_trans _ pref.toPreorder _ _ _ (@le_of_not_gt _ pref _ _ hzBelow) hnone

/-- If each buyer chooses her part of the feasible target from the target menu, the target is
the unique stable outcome under the target seller reports. -/
theorem stable_withTargetSellerReports_iff {A U : Set X} (hA : M.ManyToOneFeasible A)
    (hB : ∀ b, M.choiceB b A = M.buyerSide b A) :
    (M.withTargetSellerReports A).Stable U ↔ U = A := by
  have hChoice := M.choiceS_withTargetSellerReports hA
  constructor
  · intro hU
    have hUA : U ⊆ A := by
      intro x hx
      have hchoose := (M.withTargetSellerReports A).mem_choiceS_of_indRational hU.1 hx
      rw [hChoice] at hchoose
      exact hchoose.2.1
    by_contra hne
    have hnonempty : (A \ U).Nonempty :=
      Set.sdiff_nonempty.mpr fun hAU ↦ hne (Set.Subset.antisymm hUA hAU)
    have hmenu : U ∪ (A \ U) = A := Set.union_sdiff_cancel hUA
    apply hU.2 (A \ U)
    refine ⟨hnonempty, Set.disjoint_sdiff_left, ?_, ?_⟩
    · intro b x hx
      rw [hmenu]
      change x ∈ M.choiceB b A
      rw [hB b]
      exact ⟨hx.1.1, hx.2⟩
    · intro s x hx
      rw [hmenu, hChoice]
      exact ⟨hx.1.1, hx.1.1, hx.2⟩
  · intro h
    subst U
    refine ⟨⟨hB, ?_⟩, ?_⟩
    · intro s
      rw [hChoice]
      exact Set.inter_eq_right.mpr (M.sellerSide_subset s A)
    · intro Z hZ
      obtain ⟨z, hz⟩ := hZ.1
      have hchoose := hZ.2.2.2 ((M.withTargetSellerReports A).seller z) ⟨hz, rfl⟩
      rw [hChoice] at hchoose
      exact Set.disjoint_left.mp hZ.2.1 hz hchoose.2.1

end MathEconLib.Matching.Market
