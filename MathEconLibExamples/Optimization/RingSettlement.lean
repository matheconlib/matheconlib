/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Settlement
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Fewer payments can move more cash

Five parties sit on a ring and may pay only their two neighbours. Party 0 is owed 3, party 1 is
square, and parties 2, 3 and 4 owe 1 each.

Three payments suffice, and only one plan uses so few: `2 → 3 → 4 → 0`, paying 1, 2 and 3. It
moves 6 in cash. Routing party 2's debt through party 1 takes a fourth payment and moves only 5.
So the plan with the fewest payments does not move the least cash, unlike on a complete network
(`Settlement.IsPlan.exists_le_numPayments_volume_eq`).
-/

@[expose] public section

open Finset

namespace MathEconLib.Examples.Optimization.RingSettlement

open MathEconLib.Settlement

/-- What each party owes, net. -/
def owed : Fin 5 → ℤ := ![-3, 0, 1, 1, 1]

/-- Each party may pay its two neighbours. -/
def ring : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

/-- Pass the debts one way round: three payments. -/
def few : Fin 5 → Fin 5 → ℤ := pulse 2 3 1 + pulse 3 4 2 + pulse 4 0 3

/-- Send party 2's debt the other way, through party 1: four payments. -/
def cheap : Fin 5 → Fin 5 → ℤ := pulse 2 1 1 + pulse 1 0 1 + pulse 3 4 1 + pulse 4 0 2

theorem few_isPlan : IsPlan ring owed few := ⟨by decide, by unfold ring; decide, by decide⟩

theorem cheap_isPlan : IsPlan ring owed cheap := ⟨by decide, by unfold ring; decide, by decide⟩

theorem volume_few : volume few = 6 := by decide

theorem volume_cheap : volume cheap = 5 := by decide

/-- The one-way plan uses at most three payments. -/
theorem numPayments_few_le : numPayments few ≤ 3 := by
  have h1 := numPayments_add_le (pulse 2 3 1 + pulse 3 4 2) (pulse (4 : Fin 5) 0 (3 : ℤ))
  have h2 := numPayments_add_le (pulse 2 3 1) (pulse (3 : Fin 5) 4 (2 : ℤ))
  have h3 := numPayments_pulse_le (2 : Fin 5) 3 (1 : ℤ)
  have h4 := numPayments_pulse_le (3 : Fin 5) 4 (2 : ℤ)
  have h5 := numPayments_pulse_le (4 : Fin 5) 0 (3 : ℤ)
  unfold few
  omega

private theorem card_le_numPayments {f : Fin 5 → Fin 5 → ℤ}
    (E : Finset (Sym2 (Fin 5))) (hE : ∀ e ∈ E, e ∈ (paymentGraph f).edgeSet) :
    #E ≤ numPayments f := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hE (Set.toFinite _)

/-- Only one plan settles the ring with at most three payments. -/
theorem eq_few {f : Fin 5 → Fin 5 → ℤ} (h : IsPlan ring owed f) (hk : numPayments f ≤ 3) :
    f = few := by
  have hoff (u v : Fin 5) (huv : ¬ring.Adj u v) : f u v = 0 := by
    by_contra h0; exact huv (h.allowed u v h0)
  have z00 := hoff 0 0 (by unfold ring; decide)
  have z11 := hoff 1 1 (by unfold ring; decide)
  have z22 := hoff 2 2 (by unfold ring; decide)
  have z33 := hoff 3 3 (by unfold ring; decide)
  have z44 := hoff 4 4 (by unfold ring; decide)
  have z02 := hoff 0 2 (by unfold ring; decide)
  have z03 := hoff 0 3 (by unfold ring; decide)
  have z13 := hoff 1 3 (by unfold ring; decide)
  have z14 := hoff 1 4 (by unfold ring; decide)
  have z24 := hoff 2 4 (by unfold ring; decide)
  have a02 := h.antisymm 0 2
  have a03 := h.antisymm 0 3
  have a13 := h.antisymm 1 3
  have a14 := h.antisymm 1 4
  have a24 := h.antisymm 2 4
  have a01 := h.antisymm 0 1
  have a12 := h.antisymm 1 2
  have a23 := h.antisymm 2 3
  have a34 := h.antisymm 3 4
  have a40 := h.antisymm 4 0
  have s0 := h.settles 0
  have s1 := h.settles 1
  have s2 := h.settles 2
  have s3 := h.settles 3
  simp only [Fin.sum_univ_five, owed, Matrix.cons_val] at s0 s1 s2 s3
  have ht : f 2 1 = 0 := by
    by_contra ht
    have h10 : f 1 0 ≠ 0 := by omega
    have e21 : s(2, 1) ∈ (paymentGraph f).edgeSet := h.adj_iff.2 ht
    have e10 : s(1, 0) ∈ (paymentGraph f).edgeSet := h.adj_iff.2 h10
    have e23 (h0 : f 2 3 ≠ 0) : s(2, 3) ∈ (paymentGraph f).edgeSet := h.adj_iff.2 h0
    have e34 (h0 : f 3 4 ≠ 0) : s(3, 4) ∈ (paymentGraph f).edgeSet := h.adj_iff.2 h0
    have e40 (h0 : f 4 0 ≠ 0) : s(4, 0) ∈ (paymentGraph f).edgeSet := h.adj_iff.2 h0
    have key (E : Finset (Sym2 (Fin 5))) (hc : #E = 4)
        (hE : ∀ e ∈ E, e ∈ (paymentGraph f).edgeSet) : False := by
      have := card_le_numPayments E hE
      omega
    by_cases h23 : f 2 3 = 0
    · refine key {s(2, 1), s(1, 0), s(3, 4), s(4, 0)} (by decide) ?_
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨e21, e10, e34 (by omega), e40 (by omega)⟩
    · by_cases h34 : f 3 4 = 0
      · refine key {s(2, 1), s(1, 0), s(2, 3), s(4, 0)} (by decide) ?_
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨e21, e10, e23 h23, e40 (by omega)⟩
      · refine key {s(2, 1), s(1, 0), s(2, 3), s(3, 4)} (by decide) ?_
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨e21, e10, e23 h23, e34 h34⟩
  have few_val (u v : Fin 5) : few u v = (![![0, 0, 0, 0, -3], ![0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0], ![0, 0, -1, 0, 2], ![3, 0, 0, -2, 0]] : Fin 5 → Fin 5 → ℤ) u v := by
    revert u v; decide
  funext u v
  rw [few_val]
  fin_cases u <;> fin_cases v <;> simp <;> omega

/-- On this ring, every plan with the fewest payments moves strictly more cash than another
plan. -/
theorem fewest_payments_not_least_cash {f : Fin 5 → Fin 5 → ℤ} (h : IsPlan ring owed f)
    (hmin : ∀ g, IsPlan ring owed g → numPayments f ≤ numPayments g) :
    ∃ g, IsPlan ring owed g ∧ volume g < volume f := by
  refine ⟨cheap, cheap_isPlan, ?_⟩
  rw [eq_few h ((hmin few few_isPlan).trans numPayments_few_le), volume_few, volume_cheap]
  decide

end MathEconLib.Examples.Optimization.RingSettlement
