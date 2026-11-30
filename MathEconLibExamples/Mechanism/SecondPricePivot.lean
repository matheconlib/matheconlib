/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.Groves
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A two-bidder second-price auction

Each bidder reports a nonnegative value for a single indivisible good. The higher bidder wins,
with bidder zero taking ties. After removing a bidder the sole remaining recipient receives the
good. This has the same opponents' value as maximizing on the original outcome space, even when
the remaining bid is zero. The Clarke pivot theorem gives dominant-strategy truthfulness, and
the payment formula gives the other bid for the winner and zero for the loser.

William Vickrey (1961), *Counterspeculation, Auctions, and Competitive Sealed Tenders*.
[DOI](https://doi.org/10.1111/j.1540-6261.1961.tb02789.x).
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.SecondPricePivot

open MathEconLib.Mechanism
open scoped NNReal

/-- The sole possible recipient after bidder `i` is removed. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private theorem eq_other {i w : Fin 2} (hw : w ≠ i) : w = other i := by
  fin_cases i <;> fin_cases w <;> simp_all [other]

/-- Values are private and only the recipient values the allocation. -/
def environment : QuasilinearEnvironment (Fin 2) (fun _ ↦ ℝ≥0) (Fin 2) :=
  .ofPrivate fun i t w ↦ if w = i then (t : ℝ) else 0

/-- Award the item to bidder zero in case of equality. -/
noncomputable def winner (r : Fin 2 → ℝ≥0) : Fin 2 := if r 1 ≤ r 0 then 0 else 1

/-- The auction uses the remaining bidder as the counterfactual recipient. -/
noncomputable def auction : DirectMechanism (Fin 2) (fun _ ↦ ℝ≥0) (Fin 2) :=
  DirectMechanism.clarkePivot environment winner (fun i _ ↦ other i)

theorem totalValue_eq (r : Fin 2 → ℝ≥0) (w : Fin 2) :
    environment.totalValue r w = (r w : ℝ) := by
  simp [QuasilinearEnvironment.totalValue, environment]

theorem welfareExcl_eq (i : Fin 2) (r : Fin 2 → ℝ≥0) (w : Fin 2) :
    environment.welfareExcl i r w = if w = i then 0 else (r w : ℝ) := by
  have h := environment.value_add_welfareExcl i r w
  rw [totalValue_eq] at h
  change (if w = i then (r i : ℝ) else 0) + _ = _ at h
  by_cases hw : w = i
  · subst w
    simpa using h
  · simpa [hw] using h

theorem winner_maximizes :
    DirectMechanism.IsTotalValueMaximizingOn environment auction Set.univ := by
  rw [DirectMechanism.isTotalValueMaximizingOn_iff]
  intro r
  refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩
  change environment.totalValue r w ≤ environment.totalValue r (winner r)
  rw [totalValue_eq, totalValue_eq]
  change r w ≤ r (winner r)
  by_cases h : r 1 ≤ r 0
  · rw [winner, ite_eq_left h]
    fin_cases w
    · exact le_rfl
    · exact h
  · rw [winner, ite_eq_right h]
    fin_cases w
    · exact le_of_lt (lt_of_not_ge h)
    · exact le_rfl

/-- Removing bidder `i` restricts recipients to `{w | w ≠ i}`. On this domain the original
opponents' welfare is precisely the remaining bidder's bid. -/
theorem removal_value (i : Fin 2) (r : Fin 2 → ℝ≥0) (w : Fin 2) (hw : w ≠ i) :
    environment.welfareExcl i r w = (r (other i) : ℝ) := by
  rw [welfareExcl_eq, ite_eq_right hw, eq_other hw]

/-- The removal recipient is also an attained maximizer on the common outcome space. -/
theorem other_maximizes (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    other i ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (environment.welfareExcl i r)) Set.univ := by
  refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩
  change environment.welfareExcl i r w ≤ environment.welfareExcl i r (other i)
  rw [removal_value i r _ (other_ne i)]
  by_cases hw : w = i
  · rw [welfareExcl_eq, ite_eq_left hw]
    exact (r (other i)).property
  · exact (removal_value i r w hw).le

/-- With bidder `i` removed, the maximizer belongs to the reduced set of recipients. -/
theorem other_maximizes_after_removal (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    other i ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (environment.welfareExcl i r)) {w | w ≠ i} :=
  ⟨other_ne i, fun w _ ↦ (other_maximizes i r).2 (Set.mem_univ w)⟩

/-- Quasilinear truthfulness against arbitrary rival bids follows from the pivot theorem. -/
theorem isDSIC : DirectMechanism.IsDSIC environment auction :=
  DirectMechanism.isDSIC_clarkePivot environment winner _ Set.univ (fun i ↦ {w | w ≠ i})
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _) winner_maximizes
    other_maximizes_after_removal

/-- The winner pays the losing bid, including on a tie. The loser pays zero. -/
theorem payment (i : Fin 2) (r : Fin 2 → ℝ≥0) :
    auction.payment i r = if winner r = i then (r (other i) : ℝ) else 0 := by
  rw [auction, DirectMechanism.payment_clarkePivot, removal_value i r _ (other_ne i)]
  by_cases hw : winner r = i
  · rw [welfareExcl_eq, ite_eq_left hw, ite_eq_left hw, sub_zero]
  · rw [removal_value i r _ hw, sub_self, ite_eq_right hw]

/-- At bids `(2, 1)`, bidder zero receives the good and pays one. Seller revenue is one. -/
theorem two_one :
    let r : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1
    winner r = 0 ∧ auction.payment 0 r = 1 ∧ auction.payment 1 r = 0 ∧ auction.revenue r = 1 := by
  dsimp only
  simp only [MathEconLib.Mechanism.revenue_eq_sum_payment, Fin.sum_univ_succ, payment]
  norm_num [winner, other]

end MathEconLib.Examples.Mechanism.SecondPricePivot
