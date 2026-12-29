/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Matching

/-!
# A cumulative-offer client with unilateral but not full substitutes

One buyer accepts one contract per represented seller. For the first seller, it prefers
contract 1 to 0 without contract 2 present and prefers 0 to 1 with contract 2 present.
The other seller owns contract 2. The two sellers offer 1 and 2 in the same batch.
-/

-- The model and its supporting lemmas are local test fixtures.
set_option linter.privateModule false

open MathEconLib.Choice MathEconLib.Preferences
open MathEconLib.Matching MathEconLib.Matching.CumulativeOffer
open CumulativeOfferProcess

namespace MathEconLibTest.Matching.CumulativeOfferUnilateralSubstitutes

private def seller (x : Fin 3) : Bool := x == 2

private def buyerChoice : ChoiceFunction (Fin 3) where
  toFun A := {x ∈ A | (x = 0 → 1 ∉ A ∨ 2 ∈ A) ∧ (x = 1 → 0 ∉ A ∨ 2 ∉ A)}
  choose_subset := fun _ _ hx ↦ hx.1

private theorem buyerChoice_unilateral : buyerChoice.UnilaterallySubstitutable seller := by
  intro x z A hfresh hrejected
  have haccepted : x ∈ buyerChoice (insert x A) := by
    have h0 : x = 0 → 1 ∉ A := by
      rintro rfl h
      exact hfresh 1 h (by decide)
    have h1 : x = 1 → 0 ∉ A := by
      rintro rfl h
      exact hfresh 0 h (by decide)
    refine ⟨Set.mem_insert x A, ?_, ?_⟩
    · rintro rfl
      exact Or.inl (fun h ↦ (Set.mem_insert_iff.mp h).elim (by decide) (h0 rfl))
    · rintro rfl
      exact Or.inl (fun h ↦ (Set.mem_insert_iff.mp h).elim (by decide) (h1 rfl))
  exact (hrejected haccepted).elim

private theorem buyerChoice_consistent : buyerChoice.Consistent := by
  intro A D hAD hDA
  have h2 : (2 : Fin 3) ∈ A ↔ (2 : Fin 3) ∈ D :=
    ⟨fun h ↦ hAD ⟨h, by simp⟩, fun h ↦ hDA h⟩
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨hDA hx.1, ?_, ?_⟩
    · intro hx0
      by_cases h2D : (2 : Fin 3) ∈ D
      · exact Or.inr (h2.mpr h2D)
      · refine Or.inl fun h1A ↦ ?_
        have h1D : (1 : Fin 3) ∈ D :=
          hAD ⟨h1A, by simp, fun _ ↦ Or.inr (mt h2.mp h2D)⟩
        exact (hx.2.1 hx0).elim (fun h ↦ h h1D) h2D
    · intro hx1
      by_cases h2D : (2 : Fin 3) ∈ D
      · refine Or.inl fun h0A ↦ ?_
        have h0D : (0 : Fin 3) ∈ D :=
          hAD ⟨h0A, fun _ ↦ Or.inr (h2.mpr h2D), by simp⟩
        exact (hx.2.2 hx1).elim (fun h ↦ h h0D) (fun h ↦ h h2D)
      · exact Or.inr (mt h2.mp h2D)
  · intro x hx
    exact ⟨hAD hx,
      fun h ↦ (hx.2.1 h).imp (mt fun h ↦ hDA h) h2.mp,
      fun h ↦ (hx.2.2 h).imp (mt fun h ↦ hDA h) (mt h2.mpr)⟩

private theorem buyerChoice_feasible (A : Set (Fin 3)) : Set.InjOn seller (buyerChoice A) := by
  intro x hx y hy hxy
  have h01 (h0 : (0 : Fin 3) ∈ buyerChoice A) (h1 : (1 : Fin 3) ∈ buyerChoice A) :
      False := by
    exact (h0.2.1 rfl).elim (fun h ↦ h h1.1)
      (fun h ↦ (h1.2.2 rfl).elim (fun hn ↦ hn h0.1) (fun hn ↦ hn h))
  fin_cases x <;> fin_cases y
  all_goals first | rfl | exact (h01 hx hy).elim | exact (h01 hy hx).elim | exact nomatch hxy

/-- Contract 0 is rejected alongside 1, but chosen when contract 2 arrives. -/
example : ¬ buyerChoice.Substitutable := by
  intro h
  have hsmall : (0 : Fin 3) ∉ buyerChoice {0, 1} := by
    intro hx
    exact (hx.2.1 rfl).elim (by simp) (by decide)
  have hlarge : (0 : Fin 3) ∈ buyerChoice Set.univ :=
    ⟨Set.mem_univ _, fun _ ↦ Or.inr (Set.mem_univ _), by decide⟩
  exact hsmall (h.mem_of_subset (Set.subset_univ _) hlarge (Set.mem_insert _ _))

private abbrev sellerOrder (s : Bool) : LinearOrder (Option {x : Fin 3 // seller x = s}) :=
  inferInstanceAs (LinearOrder (WithBot {x : Fin 3 // seller x = s}))

private def market : Market Unit Bool (Fin 3) :=
  Market.ofSellerPreferences (fun _ ↦ ()) seller (fun _ ↦ buyerChoice)
    (fun {b} _ _ _ ↦ by cases b; rfl) sellerOrder

private def pref (s : Bool) : CompletePreference (Option {x : Fin 3 // market.seller x = s}) :=
  CompletePreference.ofLinearOrder (sellerOrder s)

private def process : CumulativeOfferProcess Unit Bool (Fin 3) := ofMarket market pref

private theorem heldContracts_eq_buyerChoice (A : Set (Fin 3)) :
    process.heldContracts A = buyerChoice A := by
  ext x
  rw [process.mem_heldContracts_iff]
  change x ∈ buyerChoice {y ∈ A | () = ()} ↔ x ∈ buyerChoice A
  simp

private theorem admissible (x : Fin 3) (hx : x = 1 ∨ x = 2) : process.Admissible ∅ x := by
  refine ⟨seller x, ⟨x, rfl⟩, rfl, ?_, ?_⟩
  · intro y hy
    exact (process.heldContracts_subset ∅ hy).elim
  · refine ⟨⟨by simp, ?_⟩, ?_⟩
    · change (⊥ : WithBot (process.Own (seller x))) ≤ ↑(⟨x, rfl⟩ : process.Own (seller x)) ∧
        ¬ (↑(⟨x, rfl⟩ : process.Own (seller x)) : WithBot (process.Own (seller x))) ≤ ⊥
      exact ⟨bot_le, WithBot.not_coe_le_bot _⟩
    · intro y hyRemaining
      clear hyRemaining
      change (↑y : WithBot (process.Own (seller x))) ≤ ↑(⟨x, rfl⟩ : process.Own (seller x))
      apply WithBot.coe_le_coe.mpr
      obtain ⟨y, hy⟩ := y
      change y ≤ x
      change seller y = seller x at hy
      revert hy
      rcases hx with rfl | rfl <;> fin_cases y <;> decide

private theorem run : process.Run [{1, 2}] := by
  apply Run.cons Run.nil
  refine ⟨⟨1, by simp⟩, ?_, ?_⟩
  · intro x hx
    exact admissible x (by simpa using hx)
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals first | rfl | exact nomatch hxy

private theorem held_eq : process.heldContracts (offers [{1, 2}]) = {1, 2} := by
  ext x
  rw [heldContracts_eq_buyerChoice]
  let A : Set (Fin 3) := offers [{1, 2}]
  change (x ∈ A ∧ (x = 0 → 1 ∉ A ∨ 2 ∈ A) ∧ (x = 1 → 0 ∉ A ∨ 2 ∉ A)) ↔ x ∈ {1, 2}
  fin_cases x <;> simp [A]

/-- At the accumulated menu `{0, 1}`, adding contract 2 recalls contract 0 in place
of contract 1 for the first seller. This tests preservation of feasibility at a single batch. -/
example : process.heldContracts {0, 1} = {1} ∧
    process.ValidBatch {0, 1} {2} ∧
    process.heldContracts ({0, 1} ∪ {2}) = {0, 2} ∧
    Set.InjOn process.seller {0, 2} := by
  have hbefore : process.heldContracts {0, 1} = {1} := by
    rw [heldContracts_eq_buyerChoice]
    ext x
    let A : Set (Fin 3) := {0, 1}
    change (x ∈ A ∧ (x = 0 → 1 ∉ A ∨ 2 ∈ A) ∧ (x = 1 → 0 ∉ A ∨ 2 ∉ A)) ↔ x ∈ {1}
    fin_cases x <;> simp [A]
  have hbatch : process.ValidBatch {0, 1} {2} := by
    apply (process.validBatch_singleton_iff _ _).mpr
    refine ⟨seller 2, ⟨2, rfl⟩, rfl, ?_, ⟨⟨by simp, ?_⟩, ?_⟩⟩
    · intro x hx
      rw [hbefore] at hx
      rw [Set.mem_singleton_iff.mp hx]
      decide
    · change (⊥ : WithBot (process.Own (seller 2))) ≤ ↑(⟨2, rfl⟩ : process.Own (seller 2)) ∧
        ¬ (↑(⟨2, rfl⟩ : process.Own (seller 2)) : WithBot (process.Own (seller 2))) ≤ ⊥
      exact ⟨bot_le, WithBot.not_coe_le_bot _⟩
    · intro y _
      change (↑y : WithBot (process.Own (seller 2))) ≤ ↑(⟨2, rfl⟩ : process.Own (seller 2))
      exact WithBot.coe_le_coe.mpr (Fin.le_last y.val)
  have hafter : process.heldContracts ({0, 1} ∪ {2}) = {0, 2} := by
    rw [heldContracts_eq_buyerChoice]
    ext x
    let A : Set (Fin 3) := {0, 1} ∪ {2}
    change (x ∈ A ∧ (x = 0 → 1 ∉ A ∨ 2 ∈ A) ∧ (x = 1 → 0 ∉ A ∨ 2 ∉ A)) ↔ x ∈ {0, 2}
    fin_cases x <;> simp [A]
  refine ⟨hbefore, hbatch, hafter, ?_⟩
  have hinj : Set.InjOn process.seller (process.heldContracts {0, 1}) := by
    rw [hbefore]
    exact Set.injOn_singleton _ _
  rw [← hafter]
  exact hbatch.heldContracts_injOn_of_unilaterallySubstitutable process
    (fun _ ↦ buyerChoice_unilateral) (fun _ ↦ buyerChoice_consistent) hinj
    (fun _ ↦ Set.toFinite _) (fun _ ↦ buyerChoice_feasible _)

/-- The two simultaneous offers form a feasible and individually rational allocation even
though the buyer's choice function fails full substitutability. -/
example : market.ManyToOneFeasible {1, 2} ∧ market.IndRational {1, 2} := by
  rw [← held_eq]
  have hUS : market.BuyersUnilaterallySubstitutable := fun _ ↦ buyerChoice_unilateral
  have hIRC : ∀ b, (market.choiceB b).Consistent := fun _ ↦ buyerChoice_consistent
  have hfin : ∀ b, (market.choiceB b).FiniteValued := fun _ _ ↦ Set.toFinite _
  have hfeas : market.BuyersCounterpartyFeasible := fun _ ↦ buyerChoice_feasible
  refine ⟨manyToOneFeasible_of_run_of_unilaterallySubstitutable market pref hUS hIRC hfin hfeas run,
    indRational_of_run_of_unilaterallySubstitutable market pref hUS hIRC hfin hfeas ?_ ?_ run⟩
  · exact Market.choiceS_sellerSide_ofSellerPreferences _ _ _ _ _
  · intro x hx
    let := sellerOrder (seller x)
    exact Market.mem_choiceS_singleton_ofSellerPreferences _ _ _ _ _ x (lt_iff_le_not_ge.mpr hx)

end MathEconLibTest.Matching.CumulativeOfferUnilateralSubstitutes
