/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz,
Bo Cowgill
-/
module

public import MathEconLib.Mechanism
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rochet cyclic monotonicity checks

Two negative controls show that pairwise monotonicity does not imply implementability: the
two-good, three-type control of issue #221, run through a complete one-buyer direct mechanism,
and a three-type, three-outcome example from the standalone formalization. Their cycles are
lists of types turned into closed paths of the complete quiver by `Quiver.Complete.path`. A
finite two-good rule checks attainment of a path minimum, and zero-weight round trips give
unique anchored payments in a three-report example. A posted price on a real type space checks
that Rochet's theorem applies without finiteness.
`MathEconLibTest.Mechanism.CyclicMonotonicityPublicImport` pins the public signatures.
-/

@[expose] public section

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open Quiver.Complete

namespace MathEconLibTest.Mechanism.CyclicMonotonicity

section TwoGoodControl

/-- Types of the one-buyer, two-good control in issue #221. -/
def twoGoodType : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

/-- Quantities assigned to the three types of the issue #221 control. -/
def twoGoodQuantity : Fin 3 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 0)]

/-- Linear value of a quantity bundle. -/
def twoGoodValue (t : Fin 3) (q : ℝ × ℝ) : ℝ :=
  (twoGoodType t).1 * q.1 + (twoGoodType t).2 * q.2

/-- Every two-cycle of the issue #221 control has weight zero. -/
theorem twoGood_two_cycle (s t : Fin 3) :
    misreportLoss twoGoodValue twoGoodQuantity s t +
      misreportLoss twoGoodValue twoGoodQuantity t s = 0 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [misreportLoss, twoGoodValue, twoGoodType, twoGoodQuantity]

/-- The three-type cycle `0 → 1 → 2 → 0` of the issue #221 control has weight `-1`. -/
theorem twoGood_three_cycle :
    (Quiver.Complete.path (0 : Fin 3) [1, 2] 0).addWeight
      (Quiver.Complete.weight (misreportLoss twoGoodValue twoGoodQuantity)) = -1 := by
  norm_num [misreportLoss, twoGoodValue, twoGoodType, twoGoodQuantity]

/-- The issue #221 control is not cyclically monotone. -/
theorem not_cyclicallyMonotone_twoGood :
    ¬ CyclicallyMonotone twoGoodValue twoGoodQuantity := by
  intro h
  have hnodup : ([1, 2] : List (Fin 3)).Nodup := by decide
  have := cyclicallyMonotone_iff_nodup_cycles.mp h 0 [1, 2] hnodup
  rw [twoGood_three_cycle] at this
  norm_num at this

/-- The issue #221 control as a complete one-buyer direct mechanism: no transfers make it
dominant-strategy incentive compatible. -/
theorem not_exists_isDSIC_twoGood :
    ¬ ∃ τ : (i : Unit) → Profile (fun _ : Unit ↦ Fin 3) → ℝ,
      IsDSIC (QuasilinearEnvironment.ofPrivate (Θ := fun _ : Unit ↦ Fin 3)
        fun _ ↦ twoGoodValue) ⟨fun r ↦ twoGoodQuantity (r ()), τ⟩ := by
  intro hτ
  have h := (exists_isDSIC_iff_sliceCyclicallyMonotone _ _).1 hτ () fun _ ↦ 0
  simp only [Function.update_self] at h
  exact not_cyclicallyMonotone_twoGood h

end TwoGoodControl

section FiniteMinimum

private def finiteType : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (2, 1)]

private def finiteQuantity : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1)]

private def finiteValue (t : Fin 3) (q : ℝ × ℝ) : ℝ :=
  (finiteType t).1 * q.1 + (finiteType t).2 * q.2

private def finitePayment : Fin 3 → ℝ := ![0, 1, 2]

private theorem finitePayment_le (s t : Fin 3) :
    finitePayment t - finitePayment s ≤ misreportLoss finiteValue finiteQuantity s t := by
  fin_cases s <;> fin_cases t <;>
    norm_num [finitePayment, misreportLoss, finiteValue, finiteType, finiteQuantity]

private theorem cyclicallyMonotone_finiteQuantity : CyclicallyMonotone finiteValue finiteQuantity :=
  (exists_payment_iff_cyclicallyMonotone _ _).mp
    ⟨finitePayment, (truthful_iff_sub_le_misreportLoss _ _ _).mpr finitePayment_le⟩

/-- With at most one of each good, a shortest path from type `0` to type `2` goes via type
`1`. The two edges cost `2` in total, while the direct edge costs `3`. -/
example : ∃ l : List (Fin 3), l.Nodup ∧
    (path (0 : Fin 3) l 2).addWeight (weight (misreportLoss finiteValue finiteQuantity)) = 2 ∧
    2 < (path (0 : Fin 3) [] 2).addWeight (weight (misreportLoss finiteValue finiteQuantity)) := by
  let w : ∀ {s t : Quiver.Complete (Fin 3)}, (s ⟶ t) → ℝ :=
    weight (misreportLoss finiteValue finiteQuantity)
  have hbound : 2 ≤ Quiver.pathPotential w (mk 0) (mk 2) := by
    have h := Quiver.le_pathPotential (w := w) (φ := fun t ↦ finitePayment t.as)
      (fun {s t} _ ↦ finitePayment_le s.as t.as) (a := mk 0) (t := mk 2)
    norm_num [finitePayment] at h
    exact h
  have hpath : (path (0 : Fin 3) [1] 2).addWeight w = 2 := by
    norm_num [w, misreportLoss, finiteValue, finiteType, finiteQuantity]
  have hle := cyclicallyMonotone_finiteQuantity.pathPotential_le (path 2 [] 0) (path 0 [1] 2)
  obtain ⟨l, hl, heq⟩ := cyclicallyMonotone_finiteQuantity.exists_nodup_pathPotential_eq 0 2
  refine ⟨l, hl, heq.symm.trans (le_antisymm (hle.trans_eq hpath) hbound), ?_⟩
  norm_num [misreportLoss, finiteValue, finiteType, finiteQuantity]

end FiniteMinimum

section FiniteUniqueness

/-- Each type values its assigned outcome and one other outcome at zero. The third outcome is
worth `-1`. The edges `0 → 1`, `1 → 2` and `2 → 0` all have zero misreport loss. -/
private def zeroRoundTripValue : Fin 3 → Fin 3 → ℝ := ![![0, -1, 0], ![0, 0, -1], ![-1, 0, 0]]

private theorem cyclicallyMonotone_zeroRoundTrip : CyclicallyMonotone zeroRoundTripValue id := by
  refine (exists_payment_iff_cyclicallyMonotone _ _).1 ⟨fun _ ↦ 0, ?_⟩
  intro t s
  fin_cases t <;> fin_cases s <;> norm_num [zeroRoundTripValue]

/-- The two direct edges between `0` and `2` have positive total weight. -/
example : ((path (0 : Fin 3) [] 2).comp (path 2 [] 0)).addWeight
    (weight (misreportLoss zeroRoundTripValue id)) = 1 := by
  norm_num [Quiver.Path.addWeight_comp, misreportLoss, zeroRoundTripValue]

/-- The round trip through report `1` certifies uniqueness even at `2`, where the direct
round trip has positive weight. -/
example : ∃! p : Fin 3 → ℝ,
    (∀ t s, zeroRoundTripValue t s - p s ≤ zeroRoundTripValue t t - p t) ∧ p 0 = 0 := by
  refine (existsUnique_payment_iff_forall_exists_zero_weight_round_trip
    cyclicallyMonotone_zeroRoundTrip 0).2 fun t ↦ ?_
  fin_cases t
  · refine ⟨[], [], by simp, by simp, ?_⟩
    norm_num [Quiver.Path.addWeight_comp, misreportLoss, zeroRoundTripValue]
  · refine ⟨[], [2], by simp, by simp, ?_⟩
    norm_num [Quiver.Path.addWeight_comp, misreportLoss, zeroRoundTripValue]
  · refine ⟨[1], [], by simp, by simp, ?_⟩
    norm_num [Quiver.Path.addWeight_comp, misreportLoss, zeroRoundTripValue]

end FiniteUniqueness

section ThreeTypeExample

/-- Rows are true types and columns are outcomes: `[0,-2,1]`, `[1,0,-2]`, `[-2,1,0]`. -/
def threeTypeValue : Fin 3 → Fin 3 → ℝ := ![![0, -2, 1], ![1, 0, -2], ![-2, 1, 0]]

/-- Every two-cycle of the identity allocation has nonnegative weight. -/
theorem threeType_two_cycle (s t : Fin 3) :
    0 ≤ misreportLoss threeTypeValue id s t + misreportLoss threeTypeValue id t s := by
  fin_cases s <;> fin_cases t <;> norm_num [misreportLoss, threeTypeValue]

/-- The three-cycle `0 → 1 → 2 → 0` of the identity allocation has weight `-3`. -/
theorem threeType_three_cycle :
    (Quiver.Complete.path (0 : Fin 3) [1, 2] 0).addWeight
      (Quiver.Complete.weight (misreportLoss threeTypeValue id)) = -3 := by
  norm_num [misreportLoss, threeTypeValue]

/-- Pairwise constraints hold, but no payments implement the identity allocation. -/
theorem not_exists_payment_threeType :
    ¬ ∃ p : Fin 3 → ℝ, ∀ t s,
      threeTypeValue t (id s) - p s ≤ threeTypeValue t (id t) - p t := by
  rw [exists_payment_iff_cyclicallyMonotone]
  intro h
  have := h (Quiver.Complete.path 0 [1, 2] 0)
  rw [threeType_three_cycle] at this
  norm_num at this

end ThreeTypeExample

section InfiniteTypes

/-- A buyer with real type `t` and linear value for a quantity. -/
def linearValue (t q : ℝ) : ℝ := t * q

/-- Sell one unit exactly to types at least `1`. -/
noncomputable def thresholdQuantity (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

/-- The threshold rule on the real type space is cyclically monotone, with no finiteness
instance in scope: the posted price `1` implements it. -/
theorem cyclicallyMonotone_threshold : CyclicallyMonotone linearValue thresholdQuantity := by
  rw [← exists_payment_iff_cyclicallyMonotone]
  refine ⟨thresholdQuantity, fun t s ↦ ?_⟩
  simp only [linearValue, thresholdQuantity]
  split_ifs <;> linarith

end InfiniteTypes

end MathEconLibTest.Mechanism.CyclicMonotonicity

end
