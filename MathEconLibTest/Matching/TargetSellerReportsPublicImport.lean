/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching

/-!
# Target seller reports through the matching umbrella

Pin the reported choice and unique stability statements. Apply them to a capacity-one buyer with
two sellers and a target that leaves one seller unmatched.
-/

namespace MathEconLibTest.Matching.TargetSellerReports

open MathEconLib.Choice MathEconLib.Matching

section Pins

variable {B S X : Type*} (M : Market B S X) {A U Y : Set X} {s : S}

example (x : {x : X // M.seller x = s}) :
    (Market.targetSellerReports M.seller A s).lt none (some x) ↔ (x : X) ∈ A :=
  Market.targetSellerReports_lt_none_some_iff M.seller A x

example (hA : M.ManyToOneFeasible A) :
    (M.withTargetSellerReports A).choiceS s Y = Y ∩ M.sellerSide s A :=
  M.choiceS_withTargetSellerReports hA s Y

example (hA : M.ManyToOneFeasible A) (hB : ∀ b, M.choiceB b A = M.buyerSide b A) :
    (M.withTargetSellerReports A).Stable U ↔ U = A :=
  M.stable_withTargetSellerReports_iff hA hB

end Pins

@[instance_reducible]
private def buyerOrder : LinearOrder (Option Bool) :=
  inferInstanceAs (LinearOrder (WithBot Bool))

private def capacityOne : ChoiceFunction Bool :=
  ChoiceFunction.ofOptionLinearOrder buyerOrder

example : capacityOne.UnitDemand :=
  ChoiceFunction.unitDemand_ofOptionLinearOrder buyerOrder

private def market : Market Unit Bool Bool where
  buyer := fun _ ↦ ()
  seller := id
  choiceB := fun _ ↦ capacityOne
  choiceS := fun _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset _⟩
  buyer_eq_of_mem := by
    intro b _ _ _
    cases b
    rfl
  seller_eq_of_mem := fun _ _ _ h ↦ h.elim

private def target : Set Bool := {true}

private theorem target_feasible : market.ManyToOneFeasible target := by
  intro x hx y hy h
  exact h

private theorem buyer_accepts_target (b : Unit) :
    market.choiceB b target = market.buyerSide b target := by
  ext x
  constructor
  · intro hx
    exact ⟨capacityOne.choose_subset target hx, Subsingleton.elim _ _⟩
  · rintro ⟨hx, _⟩
    have hxt : x = true := Set.mem_singleton_iff.mp hx
    subst x
    refine (ChoiceFunction.mem_ofOptionLinearOrder buyerOrder).mpr
      ⟨Set.mem_singleton _, (show (⊥ : WithBot Bool) ≤ (true : WithBot Bool) from bot_le), ?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact @le_refl _ buyerOrder.toPreorder _

/-- The capacity-one target is stable under the reports. -/
example : (market.withTargetSellerReports target).Stable target :=
  (market.stable_withTargetSellerReports_iff target_feasible buyer_accepts_target).mpr rfl

/-- Every stable outcome under the reports assigns only the target contract. -/
example (U : Set Bool) (hU : (market.withTargetSellerReports target).Stable U) :
    true ∈ U ∧ false ∉ U := by
  rw [(market.stable_withTargetSellerReports_iff target_feasible buyer_accepts_target).mp hU]
  simp [target]

/-- The unmatched seller reports the outside option above her own contract. -/
example : (Market.targetSellerReports market.seller target false).lt (some ⟨false, rfl⟩) none := by
  let pref := Market.targetSellerReports market.seller target false
  have hnot : ¬ pref.lt none (some ⟨false, rfl⟩) :=
    fun h ↦ Bool.noConfusion
      (show false = true from (Market.targetSellerReports_lt_none_some_iff _ _ _).mp h)
  exact @lt_of_le_of_ne _ pref.toPartialOrder _ _
    (@le_of_not_gt _ pref _ _ hnot) (Option.some_ne_none _)

end MathEconLibTest.Matching.TargetSellerReports
