/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/

import MathEconLib.ComparativeStatics.StrategicProtection

/-!
# A customer instead of a supplier

Protecting the first supplier is cheapest today. Choosing the customer instead
costs one more today and avoids buying a second protection after a revision.
-/

open MathEconLib.ComparativeStatics.IndustrialResilience
open MathEconLib.ComparativeStatics.ThresholdCascade

private def input (i j : Fin 3) : ℕ := if i = 2 ∧ j ≠ 2 then 1 else 0
private def e := threshold input (fun _ => 1)
private def p (i : Fin 3) : ℕ := if i = 2 then 3 else 2
private def today : Finset (Finset (Fin 3)) := {{0}}
private def stress : Finset (Finset (Fin 3)) := {{0}, {1}}
private def menu : Finset (Finset (Finset (Fin 3))) := {today, stress}
private theorem hn : menu.Nonempty := by decide
private theorem hm : Monotone e := threshold_mono input _ (fun _ _ => Nat.zero_le _)

example : optimalShields e today {2} p = {{0}} := by decide
example : strategicPlans e today {2} p hn = {{2}} := by decide
example : lifetimeBill e {2} p hn {0} = 4 := by decide
example : strategicCost e today {2} p hn = 3 := by decide
example : strategicCost e today {2} p hn <
    robustCost e today {2} p + flexibleCost e today {2} p hn := by
  rw [strategicCost_lt_iff_disjoint]
  decide

example : strategicCost e today {2} p hn = robustCost e (today ∪ stress) {2} p :=
  strategicCost_eq_jointCost e today {2} p hn hm (g := stress) (by decide) (by decide)

-- Adding the customer without dropping the supplier cannot deliver the saving.
example : lifetimeBill e {2} p hn {0} ≤ lifetimeBill e {2} p hn {0, 2} :=
  lifetimeBill_mono e {2} p hn hm (by decide)

private def nearTie (i : Fin 3) : ℕ := if i = 2 then 1001 else 1000

example : robustCost e today {2} nearTie + flexibleCost e today {2} nearTie hn = 2000 ∧
    strategicCost e today {2} nearTie hn = 1001 := by decide

-- An arbitrary tied optimum can attain the entire factor of two.
private def tie (_ : Fin 3) : ℕ := 2

example : {0} ∈ optimalShields e today {2} tie ∧ lifetimeBill e {2} tie hn {0} = 4 ∧
    strategicCost e today {2} tie hn = 2 := by decide

-- Even the best tie-break can approach the factor two. Supplier protection costs
-- n per firm and customer protection costs n + 1.
private def cost (n : ℕ) (i : Fin 3) : ℕ := if i = 2 then n + 1 else n

private theorem charge {s : Finset (Fin 3)} {i : Fin 3} (n : ℕ) (hi : i ∈ s) :
    cost n i ≤ ∑ j ∈ s, cost n j :=
  Finset.single_le_sum (f := cost n) (fun _ _ => Nat.zero_le _) hi

private theorem oldCost (n : ℕ) : robustCost e today {2} (cost n) = n := by
  apply le_antisymm
  · refine (robustCost_le e today {2} (cost n) (s := {0}) (by decide)).trans ?_
    simp [cost]
  · obtain ⟨s, hs, he⟩ := robustCost_attained e today {2} (cost n)
    rw [← he]
    have hit : ∀ s ∈ robustPlans e today {2}, 0 ∈ s ∨ 2 ∈ s := by decide
    rcases hit s ((mem_robustPlans _ _ _ _).mpr hs) with h | h
    · exact charge n h
    · exact (Nat.le_succ n).trans (charge n h)

private theorem sharpFamily (n : ℕ) (hnpos : 0 < n) :
    strategicCost e today {2} (cost n) hn = n + 1 ∧
      robustCost e today {2} (cost n) + flexibleCost e today {2} (cost n) hn = n + n := by
  constructor
  · rw [strategicCost_eq_jointCost e today {2} (cost n) hn hm (g := stress)
      (by decide) (by decide)]
    apply le_antisymm
    · refine (robustCost_le e (today ∪ stress) {2} (cost n) (s := {2}) (by decide)).trans ?_
      simp [cost]
    · obtain ⟨s, hs, he⟩ := robustCost_attained e (today ∪ stress) {2} (cost n)
      rw [← he]
      have hit : ∀ s ∈ robustPlans e (today ∪ stress) {2},
          2 ∈ s ∨ ({0, 1} : Finset (Fin 3)) ⊆ s := by decide
      rcases hit s ((mem_robustPlans _ _ _ _).mpr hs) with h | h
      · exact charge n h
      · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := cost n) h
          (fun _ _ _ => Nat.zero_le _))
        rw [Finset.sum_insert (by decide), Finset.sum_singleton]
        exact Nat.add_le_add_left hnpos n
  · rw [oldCost]
    apply congrArg (n + ·)
    apply le_antisymm
    · have ho : ({0} : Finset (Fin 3)) ∈ optimalShields e today {2} (cost n) := by
        refine Finset.mem_filter.mpr ⟨by decide, ?_⟩
        rw [Finset.sum_singleton, oldCost]
        rfl
      refine (Finset.inf'_le (worstReserve e {2} (cost n) hn) ho).trans ?_
      apply Finset.sup'_le
      intro g hg
      have hall : ∀ g ∈ menu, ({0, 1} : Finset (Fin 3)) ∈ robustPlans e g {2} := by decide
      refine (reserveCost_le e g {2} {0} (cost n)
        ((mem_robustPlans _ _ _ _).mp (hall g hg))).trans ?_
      rw [show ({0, 1} : Finset (Fin 3)) \ {0} = {1} by decide, Finset.sum_singleton]
      exact le_rfl
    · apply Finset.le_inf'
      intro s hs
      obtain ⟨_, hc⟩ := Finset.mem_filter.mp hs
      rw [oldCost] at hc
      have h0 : 0 ∈ s := by
        have hit : ∀ s ∈ robustPlans e today {2}, 0 ∈ s ∨ 2 ∈ s := by decide
        refine (hit s (Finset.mem_filter.mp hs).1).resolve_right ?_
        intro h
        exact Nat.not_succ_le_self n ((charge n h).trans_eq hc)
      have h1 : 1 ∉ s := by
        intro h
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ s := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h0
          · rw [Finset.mem_singleton.mp hi]
            exact h
        have hb := (Finset.sum_le_sum_of_subset_of_nonneg (f := cost n) hsub
          (fun _ _ _ => Nat.zero_le _)).trans_eq hc
        rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hb
        exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hnpos)) hb
      have h2 : 2 ∉ s := fun h => Nat.not_succ_le_self n ((charge n h).trans_eq hc)
      refine le_trans ?_ (Finset.le_sup' (fun g => reserveCost e g {2} s (cost n))
        (show stress ∈ menu by decide))
      obtain ⟨d, _, hd, he⟩ := reserveCost_attained e stress {2} s (cost n) hm
      rw [← he]
      have hit : ∀ t ∈ robustPlans e stress {2}, 1 ∈ t ∨ 2 ∈ t := by decide
      rcases hit _ ((mem_robustPlans _ _ _ _).mpr hd) with h | h
      · exact charge n ((Finset.mem_union.mp h).resolve_left h1)
      · exact (Nat.le_succ n).trans (charge n ((Finset.mem_union.mp h).resolve_left h2))
