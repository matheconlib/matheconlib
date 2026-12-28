/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity.AllocationGraph
public import MathEconLibExamples.Mechanism.SecondPricePivot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The allocation graph of a second-price auction

At a fixed rival bid, winning costs exactly that bid relative to losing. Strict wins and
strict losses approximate the boundary from opposite sides. We use the pivot mechanism as
an implementing payment to bound the graph weights below. The resulting tight edges force
*every* implementing payment with zero anchor to agree with the pivot payment.

## References

William Vickrey (1961), [Counterspeculation, Auctions, and Competitive Sealed Tenders](
https://doi.org/10.1111/j.1540-6261.1961.tb02789.x).
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Mechanism.SecondPriceAllocationGraph

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Examples.Mechanism.SecondPricePivot
open Set (rangeFactorization)
open scoped NNReal

/-- A bidder values only winning. -/
def gross (i : Fin 2) (t : ℝ≥0) (w : Fin 2) : ℝ := if w = i then (t : ℝ) else 0

/-- Winner as a function of a single report. -/
def award (i : Fin 2) (r : Fin 2 → ℝ≥0) (t : ℝ≥0) := winner (Function.update r i t)

variable (i : Fin 2) (r : Fin 2 → ℝ≥0)

private theorem pivot_truthful :
    ∀ t s, gross i t (award i r s) - auction.payment i (Function.update r i s) ≤
      gross i t (award i r t) - auction.payment i (Function.update r i t) :=
  DirectMechanism.IsDSIC.slice (v := gross) (M := auction) isDSIC i r

theorem cyclicallyMonotone_award : CyclicallyMonotone (gross i) (award i r) :=
  (exists_payment_iff_cyclicallyMonotone _ _).1 ⟨_, pivot_truthful i r⟩

private theorem strict_win {t : ℝ≥0} (h : r (other i) < t) : award i r t = i := by
  fin_cases i
  · change r 1 < t at h
    simp [award, winner, h.le]
  · change r 0 < t at h
    simp [award, winner, h.not_ge]

private theorem strict_loss {t : ℝ≥0} (h : t < r (other i)) : award i r t ≠ i := by
  fin_cases i
  · change t < r 1 at h
    simp [award, winner, h.not_ge]
  · change t < r 0 at h
    simp [award, winner, h.le]

private theorem pivot_charge (t : ℝ≥0) :
    auction.payment i (Function.update r i t) =
      if award i r t = i then (r (other i) : ℝ) else 0 := by
  have ho : other i ≠ i := by fin_cases i <;> decide
  rw [SecondPricePivot.payment, Function.update_of_ne ho]
  rfl

private theorem pivot_bound (s t : ℝ≥0) :
    auction.payment i (Function.update r i t) - auction.payment i (Function.update r i s) ≤
      allocationWeight (gross i) (award i r)
        (rangeFactorization (award i r) s) (rangeFactorization (award i r) t) := by
  exact payment_sub_le_allocationWeight (pivot_truthful i r) rfl rfl

/-- Both directed edges when losing and winning are attainable. -/
theorem allocationWeight_loss_win {s t : ℝ≥0} (hs : award i r s ≠ i) (ht : award i r t = i) :
    let x := rangeFactorization (award i r) s
    let y := rangeFactorization (award i r) t
    allocationWeight (gross i) (award i r) x y = r (other i) ∧
      allocationWeight (gross i) (award i r) y x = -(r (other i) : ℝ) := by
  dsimp only
  have h := cyclicallyMonotone_award i r
  have hf := pivot_bound i r s t
  have hb := pivot_bound i r t s
  simp only [pivot_charge, hs, ht, ite_true, ite_false, sub_zero, zero_sub] at hf hb
  refine ⟨le_antisymm (le_of_not_gt fun he ↦ ?_) hf,
    le_antisymm (le_of_not_gt fun he ↦ ?_) hb⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between he
    let b := NNReal.mk c ((r (other i)).coe_nonneg.trans hc.le)
    have e : award i r b = award i r t := (strict_win i r (t := b) hc).trans ht.symm
    apply hc'.not_ge
    simpa [gross, hs, ht, b] using allocationWeight_le h
      (rangeFactorization (award i r) s) (rangeFactorization (award i r) t) e
  · by_cases hz : r (other i) = 0
    · have bound := allocationWeight_le h (rangeFactorization (award i r) t)
        (rangeFactorization (award i r) s) (t := s) rfl
      simp [gross, hs, ht] at bound
      rw [hz, NNReal.coe_zero] at he
      exact he.not_ge (bound.trans (neg_le_neg s.coe_nonneg))
    obtain ⟨c, hc, hc'⟩ := exists_between
      (max_lt (NNReal.coe_pos.2 (pos_of_ne_zero hz)) (neg_lt.mp he))
    let b := NNReal.mk c ((le_max_left _ _).trans hc.le)
    have e : award i r b = award i r s := by
      have hl := strict_loss i r (t := b) hc'
      omega
    have bound := allocationWeight_le h (rangeFactorization (award i r) t)
      (rangeFactorization (award i r) s) e
    simp only [Set.rangeFactorization_coe, gross, hs, ht, ite_true, ite_false, zero_sub,
      b, NNReal.coe_mk] at bound
    exact (lt_of_le_of_lt (le_max_right _ _) hc).not_ge (le_neg.mp bound)

/-- With tie priority against zero there is no losing vertex. -/
theorem range_award_zero (hz : r 1 = 0) : Set.range (award 0 r) = {0} := by
  ext w
  simp [Set.mem_range, award, winner, hz, eq_comm]

/-- Every truthful schedule normalized at zero agrees with the pivot payment. -/
theorem payment_eq_pivot {p : ℝ≥0 → ℝ}
    (hp : ∀ t s, gross i t (award i r s) - p s ≤ gross i t (award i r t) - p t)
    (h0 : p 0 = 0) (t : ℝ≥0) : p t = auction.payment i (Function.update r i t) := by
  rw [pivot_charge]
  by_cases hs : award i r 0 = i
  · have hz : r (other i) = 0 := by
      by_contra hn
      exact strict_loss i r (pos_of_ne_zero hn) hs
    have he : award i r t = i := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact hs
      · exact strict_win i r (hz.symm ▸ pos_of_ne_zero ht)
    rw [payment_eq_of_same_fiber hp (he.trans hs.symm), h0, hz]
    simp
  by_cases ht : award i r t = i
  · rw [ite_eq_left ht]
    obtain ⟨hf, hb⟩ := allocationWeight_loss_win i r hs ht
    have hf' := (payment_sub_le_allocationWeight hp (s := 0) (t := t) rfl rfl).trans hf.le
    have hb' := (payment_sub_le_allocationWeight hp (s := t) (t := 0) rfl rfl).trans hb.le
    linarith
  · have e : award i r t = award i r 0 := by omega
    rw [ite_eq_right ht, payment_eq_of_same_fiber hp e, h0]

-- Normalizing any two truthful schedules at zero gives the same pivot payment.
-- The graph criterion therefore applies even on a singleton range or a boundary tie.
example (x y : Set.range (award i r)) :
    Quiver.pathPotential (Quiver.Complete.weight (allocationWeight (gross i) (award i r))) ⟨x⟩ ⟨y⟩ =
      -Quiver.pathPotential (Quiver.Complete.weight (allocationWeight (gross i) (award i r)))
        ⟨y⟩ ⟨x⟩ := by
  refine (forall_payment_eq_add_const_iff_allocation (cyclicallyMonotone_award i r)).mp ?_ x y
  intro p q hp hq
  refine ⟨p 0 - q 0, fun t ↦ ?_⟩
  have anchored (a : ℝ≥0 → ℝ)
      (ha : ∀ u s, gross i u (award i r s) - a s ≤ gross i u (award i r u) - a u) :
      a t - a 0 = auction.payment i (Function.update r i t) := by
    apply payment_eq_pivot i r (p := fun u ↦ a u - a 0)
    · intro u s
      linarith [ha u s]
    · exact sub_self _
  linarith [anchored p hp, anchored q hq]

/-- In particular the Rochet mechanism anchored at zero charges the pivot price. -/
theorem payment_rochet_eq_pivot :
    (rochet gross winner 0).payment i r = auction.payment i r := by
  have h : SliceCyclicallyMonotone gross winner := cyclicallyMonotone_award
  have hd := isDSIC_rochet h 0
  have he := payment_eq_pivot i r (p := fun t ↦ (rochet gross winner 0).payment i
    (Function.update r i t)) (hd.slice i r) (payment_rochet_update_anchor h 0 r i) (r i)
  simpa only [Function.update_eq_self] using he

/-- On a tie, bidder zero wins and pays the rival bid, while bidder one pays zero. -/
theorem payment_tie (he : r 1 = r 0) :
    (rochet gross winner 0).payment 0 r = r 1 ∧ (rochet gross winner 0).payment 1 r = 0 := by
  simp only [payment_rochet_eq_pivot, SecondPricePivot.payment]
  simp [winner, other, he]

/-- At bids `(2, 1)` the winner pays one and the loser pays zero. -/
theorem payment_two_one :
    let r : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 2 else 1
    (rochet gross winner 0).payment 0 r = 1 ∧ (rochet gross winner 0).payment 1 r = 0 := by
  simp only [payment_rochet_eq_pivot]
  exact ⟨two_one.2.1, two_one.2.2.1⟩

end MathEconLib.Examples.Mechanism.SecondPriceAllocationGraph

end

end
