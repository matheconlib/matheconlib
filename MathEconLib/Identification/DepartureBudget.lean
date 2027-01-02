/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Set.Basic
import MathEconLib.ForMathlib.Analysis.Convex.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive departure budgets with signed loadings

Separate symmetric coordinate bounds form a Cartesian box. Its exact linear
image has radius equal to the sum of absolute loadings times allowances.
Allowing the entire box suffices for sharpness. With additional restrictions,
check which bias values remain attainable. No stochastic independence is assumed.

A caller supplies the signed loading of each primitive disturbance. If one
disturbance enters several terms, combine its signed loadings first. The
application must show which joint departures the economic model permits.
The DiD and instrumental-variable tests use this result independently.
-/

@[expose] public noncomputable section

namespace MathEconLib.Identification.DepartureBudget

variable {I : Type*} [Fintype I]

/-- Departures can vary freely within their separate symmetric allowances. -/
def departures (r : I → ℝ) : Set (I → ℝ) := {z | ∀ i, |z i| ≤ r i}

/-- Bias induced by signed loadings on the departure coordinates. -/
def bias (w z : I → ℝ) : ℝ := ∑ i, w i * z i

/-- Each coordinate contributes its allowance times the absolute loading. -/
def total (w r : I → ℝ) : ℝ := ∑ i, |w i| * r i

/-- Nonnegative marginal radii give a nonnegative total. -/
theorem total_nonneg (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    0 ≤ total w r :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hr i)

/-- The whole closed interval is attained, including both worst-case endpoints. -/
theorem image_eq_Icc (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    bias w '' departures r = Set.Icc (-(total w r)) (total w r) := by
  have hbox : departures r = Set.Icc (-r) r := by
    ext z
    simp only [departures, Set.mem_ofPred_eq, abs_le, forall_and, Set.mem_Icc, Pi.le_def,
      Pi.neg_apply]
  rw [hbox]
  exact image_dotProduct_Icc w r hr

/-- Containment needs only the coordinate bounds, even if the box is not sharp. -/
theorem abs_bias_le (w : I → ℝ) {r z : I → ℝ} (hz : z ∈ departures r) :
    |bias w z| ≤ total w r := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ (abs_nonneg _).trans (hz i)
  rw [abs_le, ← Set.mem_Icc, ← image_eq_Icc w hr]
  exact ⟨z, hz, rfl⟩

/-- Choose each coordinate's sign to maximize its contribution. -/
def maximizingCorner (w r : I → ℝ) (i : I) : ℝ :=
  if 0 ≤ w i then r i else -r i

omit [Fintype I] in
/-- The worst-case vector respects each marginal bound. -/
theorem maximizingCorner_mem (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    maximizingCorner w r ∈ departures r := by
  intro i
  unfold maximizingCorner
  split <;> simp [abs_of_nonneg (hr i)]

/-- The adverse endpoint is attained. -/
theorem bias_maximizingCorner (w r : I → ℝ) :
    bias w (maximizingCorner w r) = total w r := by
  unfold bias total maximizingCorner
  apply Finset.sum_congr rfl
  intro i _
  by_cases hw : 0 ≤ w i
  · rw [ite_eq_left hw, abs_of_nonneg hw]
  · rw [ite_eq_right hw, abs_of_neg (lt_of_not_ge hw)]
    ring

/-- Rescaling a feasible ray rescales its signed effect. -/
theorem bias_scale (w z : I → ℝ) (a : ℝ) :
    bias w (fun i ↦ a * z i) = a * bias w z :=
  dotProduct_smul a w z

/-- A strict sign guarantee includes the maximizing endpoint. -/
theorem positive_iff (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (D : ℝ) :
    (∀ z ∈ departures r, 0 < D - bias w z) ↔ total w r < D := by
  constructor
  · intro h
    have hc := h (maximizingCorner w r) (maximizingCorner_mem w hr)
    rw [bias_maximizingCorner] at hc
    linarith only [hc]
  · intro h z hz
    have hu := (abs_le.mp (abs_bias_le w hz)).2
    linarith only [h, hu]

/-- Sign failure is witnessed jointly by the maximizing corner. -/
theorem sign_failure_iff (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (D : ℝ) :
    (∃ z ∈ departures r, D - bias w z ≤ 0) ↔ D ≤ total w r := by
  constructor
  · rintro ⟨z, hz, hfail⟩
    have hu := (abs_le.mp (abs_bias_le w hz)).2
    linarith only [hfail, hu]
  · intro h
    refine ⟨maximizingCorner w r, maximizingCorner_mem w hr, ?_⟩
    rw [bias_maximizingCorner]
    linarith only [h]

/-- Extra allowances contribute additively to the worst-case bias budget. -/
theorem total_add (w r s : I → ℝ) :
    total w (fun i ↦ r i + s i) = total w r + total w s := by
  unfold total
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

/-- Make one restriction exact while retaining every other departure allowance. -/
def exactAt (r : I → ℝ) (j : I) : I → ℝ := by
  classical
  exact fun i ↦ if i = j then 0 else r i

/-- Enforcing one restriction removes exactly its contribution to the budget. -/
theorem total_exactAt (w r : I → ℝ) (j : I) :
    total w (exactAt r j) = total w r - |w j| * r j := by
  classical
  have hterm (i : I) : |w i| * exactAt r j i =
      |w i| * r i - (if i = j then |w i| * r i else 0) := by
    by_cases hi : i = j <;> simp [exactAt, hi]
  calc
    total w (exactAt r j) =
        ∑ i, (|w i| * r i - (if i = j then |w i| * r i else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = total w r - |w j| * r j := by
      rw [Finset.sum_sub_distrib]
      simp [total, Finset.sum_ite_eq']

/-- A chosen restriction is pivotal precisely when its budget contribution
crosses the strict sign threshold. Other departure allowances stay fixed. -/
theorem pivotal_iff (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    (j : I) (D : ℝ) :
    ((∀ z ∈ departures (exactAt r j), 0 < D - bias w z) ∧
      (∃ z ∈ departures r, D - bias w z ≤ 0)) ↔
      total w r - |w j| * r j < D ∧ D ≤ total w r := by
  have hr' : ∀ i, 0 ≤ exactAt r j i := by
    intro i
    unfold exactAt
    split
    · exact le_rfl
    · exact hr i
  rw [positive_iff w hr' D, sign_failure_iff w hr D, total_exactAt]

end MathEconLib.Identification.DepartureBudget
