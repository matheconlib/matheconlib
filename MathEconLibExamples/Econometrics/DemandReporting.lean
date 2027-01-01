/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A minimax demand report outside the identified set

At prices 0, 1, 2 and 3 the reported quantities are 12, 13, 10 and 3.
True demand is affine, weakly decreasing and nonnegative at every test price.
All but at most one quantity report are accurate within one unit.

The slope can only be −5 or −1. Under absolute loss the unique minimax report
is −3, which no compatible demand curve attains. Requiring an attainable report
doubles the worst error for this observation. No sampling model is needed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.DemandReporting

open MathEconLib.Identification

/-- Each model specifies an intercept, a slope and the reported quantities.
The exceptional price is unknown and may differ across explanations. -/
def models : Set (ℝ × ℝ × (Fin 4 → ℝ)) :=
  {m | m.2.1 ≤ 0 ∧ (∀ i : Fin 4, 0 ≤ m.1 + (i.val : ℝ) * m.2.1) ∧
    ∃ j : Fin 4, ∀ i : Fin 4, i ≠ j → |m.2.2 i - (m.1 + (i.val : ℝ) * m.2.1)| ≤ 1}

/-- The four reports in order of increasing price. -/
def reports (i : Fin 4) : ℝ :=
  if i = 0 then 12 else if i = 1 then 13 else if i = 2 then 10 else 3

/-- The seller observes reports and wants the marginal demand response. -/
def slopes : Set ℝ :=
  identifiedSet models (fun m => m.2.2) (fun m => m.2.1) reports

@[local simp] private theorem val_three : (3 : Fin 4).val = 3 := rfl

private theorem cases_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

/-- A steep line can discard the first report and a flatter one can discard the last.
Discarding either interior report leaves incompatible restrictions. -/
theorem slopes_eq : slopes = {(-5 : ℝ), -1} := by
  ext u
  rw [slopes, mem_identifiedSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨b, v, q⟩, ⟨_, _, j, hj⟩, hq, rfl⟩
    change q = reports at hq
    subst q
    change v = -5 ∨ v = -1
    rcases cases_four j with rfl | rfl | rfl | rfl
    · have h1 := hj 1 (by decide)
      have h2 := hj 2 (by decide)
      have h3 := hj 3 (by decide)
      norm_num [reports, abs_le] at h1 h2 h3
      left
      linarith
    · have h0 := hj 0 (by decide)
      have h2 := hj 2 (by decide)
      have h3 := hj 3 (by decide)
      norm_num [reports, abs_le] at h0 h2 h3
      exfalso
      linarith
    · have h0 := hj 0 (by decide)
      have h1 := hj 1 (by decide)
      have h3 := hj 3 (by decide)
      norm_num [reports, abs_le] at h0 h1 h3
      exfalso
      linarith
    · have h0 := hj 0 (by decide)
      have h1 := hj 1 (by decide)
      have h2 := hj 2 (by decide)
      norm_num [reports, abs_le] at h0 h1 h2
      right
      linarith
  · rintro (rfl | rfl)
    · refine ⟨(19, -5, reports), ⟨by norm_num, ?_, 0, ?_⟩, rfl, rfl⟩
      · intro i
        rcases cases_four i with rfl | rfl | rfl | rfl <;> norm_num
      · intro i hi
        rcases cases_four i with rfl | rfl | rfl | rfl <;> norm_num [reports, abs_le] at *
    · refine ⟨(13, -1, reports), ⟨by norm_num, ?_, 3, ?_⟩, rfl, rfl⟩
      · intro i
        rcases cases_four i with rfl | rfl | rfl | rfl <;> norm_num
      · intro i hi
        rcases cases_four i with rfl | rfl | rfl | rfl <;> norm_num [reports, abs_le] at *

/-- Exactly which reports achieve an absolute error bound on this identified set? -/
theorem covers_iff (a R : ℝ) :
    (∀ u ∈ slopes, |a - u| ≤ R) ↔ 2 + |a + 3| ≤ R := by
  rw [slopes_eq]
  conv => rhs; rw [← le_sub_iff_add_le']
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton, abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> constructor <;> linarith

/-- The unique report with error at most two is excluded by the observations. -/
theorem unique_center (a : ℝ) :
    (∀ u ∈ slopes, |a - u| ≤ 2) ↔ a = -3 := by
  rw [covers_iff]
  constructor
  · intro h
    linarith [(le_abs_self (a + 3)), neg_le_abs (a + 3)]
  · rintro rfl
    norm_num

/-- Requiring a feasible slope raises the minimum error bound from two to four. -/
theorem feasible_iff (R : ℝ) :
    (∃ a ∈ slopes, ∀ u ∈ slopes, |a - u| ≤ R) ↔ 4 ≤ R := by
  simp_rw [covers_iff]
  rw [slopes_eq]
  norm_num [Set.exists_mem_insert, Set.exists_mem_singleton]

end MathEconLib.Examples.Econometrics.DemandReporting
