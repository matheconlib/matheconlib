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

/-- Containment needs only the coordinate bounds, even if the box is not sharp. -/
theorem abs_bias_le (w : I → ℝ) {r z : I → ℝ} (hz : z ∈ departures r) :
    |bias w z| ≤ total w r := by
  calc
    |bias w z| ≤ ∑ i, |w i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ total w r := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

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
    bias w (fun i ↦ a * z i) = a * bias w z := by
  unfold bias
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The whole closed interval is attained, including both worst-case endpoints. -/
theorem image_eq_Icc (w : I → ℝ) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    bias w '' departures r = Set.Icc (-(total w r)) (total w r) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact abs_le.mp (abs_bias_le w hz)
  · intro hx
    have htotal := total_nonneg w hr
    by_cases hzero : total w r = 0
    · have hxzero : x = 0 := by
        rcases hx with ⟨hl, hu⟩
        rw [hzero] at hl hu
        linarith
      refine ⟨fun _ ↦ 0, fun i ↦ ?_, ?_⟩
      · simpa only [abs_zero] using hr i
      · simp [bias, hxzero]
    · have hpos : 0 < total w r := lt_of_le_of_ne htotal (Ne.symm hzero)
      have hscale : |x / total w r| ≤ 1 := by
        rw [abs_div, abs_of_nonneg htotal]
        apply (div_le_iff₀ hpos).2
        simpa only [one_mul] using (abs_le.mpr hx)
      refine ⟨fun i ↦ (x / total w r) * maximizingCorner w r i, ?_, ?_⟩
      · intro i
        rw [abs_mul]
        calc
          |x / total w r| * |maximizingCorner w r i| ≤
              1 * |maximizingCorner w r i| :=
            mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
          _ ≤ r i := by simpa only [one_mul] using maximizingCorner_mem w hr i
      · rw [bias_scale, bias_maximizingCorner]
        exact div_mul_cancel₀ x hzero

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
