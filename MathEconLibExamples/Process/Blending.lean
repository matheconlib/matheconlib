/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Least-cost blending with a minimum assay

A plant buys divisible feeds at constant prices. Mixing conserves total mass and the
mass of a measured component. A line below all feed prices as a function of assay
gives a cost floor and identifies every minimizer when the floor is attained.
-/

@[expose] public section

namespace MathEconLibExamples.Blending

open MathEconLib MathEconLib.Preferences

variable {I : Type*} [Fintype I]

/-- Expenditure at unit prices, also used for component mass at given assays. -/
noncomputable def total (p x : I → ℝ) : ℝ := ∑ i, p i * x i

/-- Make mass `d` at minimum mass fraction `q`, using feed assays `a`. -/
def feasible (a : I → ℝ) (d q : ℝ) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = d ∧ q * d ≤ total a x}

/-- A used feed lies on the price line and a priced assay constraint binds. -/
def tight (a p : I → ℝ) (d q b m : ℝ) (x : I → ℝ) : Prop :=
  (∀ i, (p i - (b + m * a i)) * x i = 0) ∧ m * (total a x - q * d) = 0

variable {a p x y : I → ℝ} {d q b m : ℝ}

/-- Exact decomposition into feed premia and the cost of excess quality. -/
theorem gap (p : I → ℝ) (b m : ℝ) (hx : x ∈ feasible a d q) :
    total p x - (b + m * q) * d =
      ∑ i, (p i - (b + m * a i)) * x i + m * (total a x - q * d) := by
  unfold total
  simp_rw [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hx.2.1]
  ring

/-- The price line gives a sharp bound whenever a tight blend exists. -/
theorem floor_and_eq (hm : 0 ≤ m) (hp : ∀ i, b + m * a i ≤ p i)
    (hx : x ∈ feasible a d q) :
    (b + m * q) * d ≤ total p x ∧
    (total p x = (b + m * q) * d ↔ tight a p d q b m x) := by
  have h := fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (sub_nonneg.mpr (hp i)) (hx.1 i)
  have hs := Finset.sum_nonneg h
  have ht := mul_nonneg hm (sub_nonneg.mpr hx.2.2)
  rw [← sub_nonneg, ← sub_eq_zero, gap p b m hx]
  refine ⟨add_nonneg hs ht, ?_⟩
  rw [add_eq_zero_iff_of_nonneg hs ht, Finset.sum_eq_zero_iff_of_nonneg h]
  simp [tight]

/-- One attaining recipe certifies the entire set of least-cost recipes. -/
theorem mem_maximizers_iff (hm : 0 ≤ m) (hp : ∀ i, b + m * a i ≤ p i)
    (hx : x ∈ feasible a d q) (ht : tight a p d q b m x) :
    y ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -total p z) (feasible a d q) ↔
      y ∈ feasible a d q ∧ tight a p d q b m y := by
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hy, hbest⟩
    have h := floor_and_eq hm hp hy
    refine ⟨hy, h.2.mp (le_antisymm ?_ h.1)⟩
    rw [← (floor_and_eq hm hp hx).2.mpr ht]
    exact neg_le_neg_iff.mp (hbest hx)
  · rintro ⟨hy, ht'⟩
    refine ⟨hy, fun z hz ↦ neg_le_neg ?_⟩
    rw [(floor_and_eq hm hp hy).2.mpr ht']
    exact (floor_and_eq hm hp hz).1

/-- Any ten units meeting the 40% specification cost at least 40. -/
example : ∀ y ∈ feasible (fun i : Bool ↦ if i then 0.6 else 0.2) 10 0.4,
    40 ≤ total (fun i ↦ if i then 6 else 2) y := by
  intro y hy
  have h := (floor_and_eq (m := 10) (b := 0) (p := fun i ↦ if i then 6 else 2)
    (by norm_num) (by intro i; cases i <;> norm_num) hy).1
  norm_num at h
  exact h

/-- The bound is attained using five units of each feed. -/
example : (fun _ : Bool ↦ (5 : ℝ)) ∈
    feasible (fun i ↦ if i then 0.6 else 0.2) 10 0.4 ∧
    total (fun i : Bool ↦ if i then 6 else 2) (fun _ ↦ 5) = 40 := by
  norm_num [feasible, total]

end MathEconLibExamples.Blending
