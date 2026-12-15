/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Auction.Affiliation.FiniteCondExp
public import MathEconLib.ForMathlib.Order.StrongSetOrder

/-! # Finite affiliation on a product grid

Two overlapping boxes and two coordinate fibers illustrate the signed-payoff
comparison, including a weight function with zeros. A monotone report that
does not preserve meet and join gives the boundary counterexample.
-/

@[expose] public section

open Finset

namespace MathEconLib.Auction.Affiliation.WeightedEventExamples

/-- The three-by-three grid with the coordinatewise order. -/
abbrev Grid := Fin 3 × Fin 3

/-- The lower box, with both coordinates in `{0,1}`. -/
def lowerBox : Finset Grid := {(0, 0), (0, 1), (1, 0), (1, 1)}

/-- The upper box, with both coordinates in `{1,2}`. -/
def upperBox : Finset Grid := {(1, 1), (1, 2), (2, 1), (2, 2)}

/-- A product weight vanishing exactly at first-coordinate value one. -/
noncomputable def weight (x : Grid) : ℝ := if x.1 = 1 then 0 else 1

/-- A signed increasing payoff. -/
noncomputable def payoff (x : Grid) : ℝ := (x.1.val : ℝ) + x.2.val - 2

private theorem weight_nonneg (x : Grid) : 0 ≤ weight x := by
  unfold weight
  split <;> norm_num

private theorem payoff_monotone : Monotone payoff := by
  intro x y h
  have h1 : (x.1.val : ℝ) ≤ y.1.val := by exact_mod_cast h.1
  have h2 : (x.2.val : ℝ) ≤ y.2.val := by exact_mod_cast h.2
  exact sub_le_sub_right (add_le_add h1 h2) 2

private theorem weight_product (a b : Grid) :
    weight a * weight b ≤ weight (a ⊓ b) * weight (a ⊔ b) := by
  let w : Fin 3 → ℝ := fun x ↦ if x = 1 then 0 else 1
  change w a.1 * w b.1 ≤ w (a.1 ⊓ b.1) * w (a.1 ⊔ b.1)
  rcases le_total a.1 b.1 with h | h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm (w b.1)]

private theorem boxes_ordered : StrongSetLE (lowerBox : Set Grid) (upperBox : Set Grid) := by
  have hl : (lowerBox : Set Grid) = Set.Icc (0, 0) (1, 1) := by
    have h : ∀ x : Grid, x ∈ lowerBox ↔ (0, 0) ≤ x ∧ x ≤ (1, 1) := by decide
    ext x
    exact h x
  have hu : (upperBox : Set Grid) = Set.Icc (1, 1) (2, 2) := by
    have h : ∀ x : Grid, x ∈ upperBox ↔ (1, 1) ≤ x ∧ x ≤ (2, 2) := by decide
    ext x
    exact h x
  rw [hl, hu]
  exact strongSetLE_Icc (show (0, 0) ≤ ((1, 1) : Grid) by decide)
    (show (1, 1) ≤ ((2, 2) : Grid) by decide)

/-- Both events have mass two, although some of their points have zero weight. -/
theorem box_masses :
    (∑ x ∈ lowerBox, weight x) = 2 ∧ (∑ x ∈ upperBox, weight x) = 2 := by
  constructor <;> norm_num [lowerBox, upperBox, weight, Finset.sum_insert]

/-- The general comparison applies even to overlapping events with zero weights. -/
theorem boxes_condExp_le : condExpOn weight payoff lowerBox ≤ condExpOn weight payoff upperBox := by
  apply condExpOn_le_condExpOn_of_strongSetLE boxes_ordered
  · exact fun x _ ↦ weight_nonneg x
  · exact payoff_monotone.monotoneOn _
  · exact fun a _ b _ ↦ weight_product a b
  · rw [box_masses.1]
    norm_num
  · rw [box_masses.2]
    norm_num

/-- The lower and upper conditional payoffs are respectively minus and plus three halves. -/
theorem box_condExp_values :
    condExpOn weight payoff lowerBox = -(3 / 2) ∧
      condExpOn weight payoff upperBox = 3 / 2 := by
  constructor <;> norm_num [condExpOn, lowerBox, upperBox, weight, payoff, Finset.sum_insert]

/-- The coordinate observation is a lattice homomorphism. -/
def firstCoordinate : LatticeHom Grid (Fin 3) where
  toFun := Prod.fst
  map_sup' := fun _ _ ↦ rfl
  map_inf' := fun _ _ ↦ rfl

/-- All points with first coordinate zero. -/
def lowerFiber : Finset Grid := {(0, 0), (0, 1), (0, 2)}

/-- All points with first coordinate two. -/
def upperFiber : Finset Grid := {(2, 0), (2, 1), (2, 2)}

private theorem mem_lowerFiber (x : Grid) : x ∈ lowerFiber ↔ firstCoordinate x = 0 := by
  have h : ∀ y : Grid, y ∈ lowerFiber ↔ y.1 = 0 := by decide
  exact h x

private theorem mem_upperFiber (x : Grid) : x ∈ upperFiber ↔ firstCoordinate x = 2 := by
  have h : ∀ y : Grid, y ∈ upperFiber ↔ y.1 = 2 := by decide
  exact h x

private theorem fibers_ordered : StrongSetLE (lowerFiber : Set Grid) (upperFiber : Set Grid) := by
  have hlower : (lowerFiber : Set Grid) = firstCoordinate ⁻¹' {(0 : Fin 3)} :=
    Set.ext mem_lowerFiber
  have hupper : (upperFiber : Set Grid) = firstCoordinate ⁻¹' {(2 : Fin 3)} :=
    Set.ext mem_upperFiber
  rw [hlower, hupper]
  exact (strongSetLE_singleton_iff.mpr (by decide : (0 : Fin 3) ≤ 2)).preimage_latticeHom
    firstCoordinate

/-- The same theorem compares the positive-mass fibers of a lattice-homomorphic observation. -/
theorem fibers_condExp_le :
    condExpOn weight payoff lowerFiber ≤ condExpOn weight payoff upperFiber := by
  apply condExpOn_le_condExpOn_of_strongSetLE fibers_ordered
  · exact fun x _ ↦ weight_nonneg x
  · exact payoff_monotone.monotoneOn _
  · exact fun a _ b _ ↦ weight_product a b
  · norm_num [lowerFiber, weight, Finset.sum_insert]
  · norm_num [upperFiber, weight, Finset.sum_insert]

/-- The same report fibers have ordered payoffs when each contains a zero-weight point.
Swapping the coordinates of `weight` makes each fiber's weights `1, 0, 1`. -/
theorem fibers_condExp_le_with_zero_weights :
    condExpOn (fun x ↦ weight x.swap) payoff lowerFiber ≤
      condExpOn (fun x ↦ weight x.swap) payoff upperFiber := by
  apply condExpOn_le_condExpOn_of_strongSetLE fibers_ordered
  · exact fun x _ ↦ weight_nonneg x.swap
  · exact payoff_monotone.monotoneOn _
  · exact fun a _ b _ ↦ weight_product a.swap b.swap
  · norm_num [lowerFiber, weight, Finset.sum_insert]
  · norm_num [upperFiber, weight, Finset.sum_insert]

/-- A binary observation that is monotone but not a lattice homomorphism. -/
def report (x : Fin 2 × Fin 2) : ℕ := x.1.val + 2 * x.2.val

/-- Increasing either signal increases the report. -/
theorem report_monotone : Monotone report := by
  intro a b h
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_left 2 h.2)

/-- At the two incomparable signals with reports one and two, join preservation fails. -/
theorem report_not_preserves_join :
    report ((1, 0) ⊔ (0, 1)) ≠ report (1, 0) ⊔ report (0, 1) := by decide

/-- Under uniform weights, the report-one conditional payoff exceeds the report-two payoff.
The two singleton events are the fibers of reports one and two. -/
theorem report_condExp_reversal :
    condExpOn (fun _ ↦ 1) (fun x : Fin 2 × Fin 2 ↦ (x.1.val : ℝ)) {(0, 1)} <
      condExpOn (fun _ ↦ 1) (fun x : Fin 2 × Fin 2 ↦ (x.1.val : ℝ)) {(1, 0)} := by
  norm_num [condExpOn]

end MathEconLib.Auction.Affiliation.WeightedEventExamples

end
