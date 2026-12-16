/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Contracts.StableSizeBound
import Mathlib.Tactic.FinCases

/-!
# A stable outcome attaining the size bound

The middle contract in a three-contract path is stable: its endpoints both
prefer it to the incident alternative. The two outside contracts are disjoint
and individually rational. The stable outcome therefore attains the lower
bound of one half of the comparison size.
-/

@[expose] public section

namespace MathEconLib.Examples.Matching.StableSizeBound

open MathEconLib.Matching MathEconLib.Choice

/-! ### Ranked unit-demand choice on an agent's own contracts -/

/-- Choose the lowest-ranked own contract in the menu, if any. -/
def topChoice {X : Type*} (own : Set X) (r : X → ℕ) : ChoiceFunction X where
  toFun Y := {x ∈ Y ∩ own | ∀ y ∈ Y ∩ own, r x ≤ r y}
  choose_subset _Y _ hx := hx.1.1

@[simp] theorem mem_topChoice {X : Type*} {own : Set X} {r : X → ℕ}
    {Y : Set X} {x : X} :
    x ∈ topChoice own r Y ↔ x ∈ Y ∩ own ∧ ∀ y ∈ Y ∩ own, r x ≤ r y :=
  Iff.rfl

theorem topChoice_unitDemand {X : Type*} {own : Set X} {r : X → ℕ}
    (hr : Set.InjOn r own) : (topChoice own r).UnitDemand := by
  intro Y x hx y hy
  exact hr hx.1.2 hy.1.2 (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

theorem topChoice_consistent {X : Type*} [Finite X] {own : Set X} {r : X → ℕ}
    (hr : Set.InjOn r own) : (topChoice own r).Consistent := by
  intro Y Z hCY hZY
  ext x
  constructor
  · intro hx
    -- A minimizer of `Y ∩ own` is chosen from `Y`, hence lies in `Z`;
    -- minimality on both sides and injectivity identify it with `x`.
    have hne : (Y ∩ own).Nonempty := ⟨x, hZY hx.1.1, hx.1.2⟩
    obtain ⟨w, hw, hwmin⟩ :=
      (Set.toFinite (Y ∩ own)).exists_minimalFor r (Y ∩ own) hne
    have hwle : ∀ y ∈ Y ∩ own, r w ≤ r y := by
      intro y hy
      by_contra h
      exact absurd (hwmin hy (le_of_not_ge h)) (not_le_of_gt (lt_of_not_ge h))
    have hwC : w ∈ topChoice own r Y := ⟨hw, hwle⟩
    have hwZ : w ∈ Z ∩ own := ⟨hCY hwC, hw.2⟩
    have h1 : r x ≤ r w := hx.2 w hwZ
    have h2 : r w ≤ r x := hwle x ⟨hZY hx.1.1, hx.1.2⟩
    have : x = w := hr hx.1.2 hw.2 (le_antisymm h1 h2)
    rw [this]; exact hwC
  · intro hx
    exact ⟨⟨hCY hx, hx.1.2⟩,
      fun y hy => hx.2 y ⟨hZY hy.1, hy.2⟩⟩

/-! ### Tightness: stable size 1, individually rational size 2 -/

/-- Contracts `0, 1, 2` are `m₁w₁, m₁w₂, m₂w₁`. Buyer `0` prefers `0` to `1`;
seller `0` prefers `0` to `2`. The stable outcome `{0}` and the individually
rational outcome `{1, 2}` attain equality in the size bound. -/
def tightMarket : Market (Fin 2) (Fin 2) (Fin 3) where
  buyer x := if x = 2 then 1 else 0
  seller x := if x = 1 then 1 else 0
  choiceB b := topChoice {x | (if x = 2 then (1 : Fin 2) else 0) = b}
    (fun x => if b = 0 then x.val else if x = 2 then 0 else x.val + 1)
  choiceS s := topChoice {x | (if x = 1 then (1 : Fin 2) else 0) = s}
    (fun x => if s = 0 then (if x = 0 then 0 else if x = 2 then 1 else 2)
      else if x = 1 then 0 else x.val + 1)
  buyer_eq_of_mem := by
    intro b _Y _x hx; exact (mem_topChoice.mp hx).1.2
  seller_eq_of_mem := by
    intro s _Y _x hx; exact (mem_topChoice.mp hx).1.2

theorem tightMarket_substitutable : tightMarket.Substitutable := by
  constructor <;> intro b
  · exact ChoiceFunction.UnitDemand.substitutable
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
  · exact ChoiceFunction.UnitDemand.substitutable
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))

theorem tightMarket_sizeMonotone : tightMarket.SizeMonotone := by
  constructor <;> intro b
  · exact ChoiceFunction.UnitDemand.sizeMonotone
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
  · exact ChoiceFunction.UnitDemand.sizeMonotone
      (topChoice_unitDemand (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))
      (topChoice_consistent (by
        intro x hx y hy h
        fin_cases b <;> fin_cases x <;> fin_cases y <;>
          simp_all))

theorem tightMarket_stable : tightMarket.Stable {0} := by
  refine Market.PairwiseStable.stable_of_substitutable tightMarket
    tightMarket_substitutable ⟨?_, ?_⟩
  · constructor <;> intro b <;> fin_cases b <;>
      ext x <;> fin_cases x <;>
      simp [tightMarket, Market.buyerSide, Market.sellerSide]
  · intro z hz
    fin_cases z <;>
      simp [tightMarket, Market.blocks_singleton_iff] at hz

theorem tightMarket_indRational : tightMarket.IndRational {1, 2} := by
  constructor <;> intro b <;> fin_cases b <;>
    ext x <;> fin_cases x <;>
    simp [tightMarket, Market.buyerSide, Market.sellerSide]

/-- The bound is attained: `|{1,2}| + |{0} ∩ {1,2}| = 2 * |{0}|`. -/
theorem tightMarket_equality :
    ({1, 2} : Set (Fin 3)).ncard + ({0} ∩ {1, 2} : Set (Fin 3)).ncard
      = 2 * ({0} : Set (Fin 3)).ncard := by
  have h1 : ({1, 2} : Set (Fin 3)).ncard = 2 :=
    Set.ncard_pair (by decide)
  have h2 : ({0} ∩ {1, 2} : Set (Fin 3)) = ∅ := by
    ext x; fin_cases x <;> simp
  simp [h1, h2]


/-- Apply the size bound to the three-contract market. -/
theorem tightMarket_bound :
    ({1, 2} : Set (Fin 3)).ncard + ({0} ∩ {1, 2} : Set (Fin 3)).ncard
      ≤ 2 * ({0} : Set (Fin 3)).ncard :=
  tightMarket.ncard_add_ncard_inter_le_two_mul_ncard_of_stable
    tightMarket_substitutable tightMarket_sizeMonotone (Set.toFinite _) (Set.toFinite _)
    tightMarket_stable tightMarket_indRational

end MathEconLib.Examples.Matching.StableSizeBound
