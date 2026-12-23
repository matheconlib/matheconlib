/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
import Mathlib.Tactic.Linarith

/-!
# Income floors and insurance deductibles

The same lower-tail test prices two policies on a finite population. A transfer agency can
observe income and target households without administrative costs. An insurer observes losses
and pays the entire excess above the deductible. Budgets are expectations per person or policy.
Neither calculation assumes equal weights or rules out ties at the threshold.
-/

public section

namespace MathEconLib.Probability.FinDist.Examples

variable {α : Type*} [Fintype α] (d : FinDist α)

private theorem shortfall_le_iff (x : α → ℝ) (z b : ℝ) :
    d.expect (fun i ↦ max (z - x i) 0) ≤ b ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, p * z - d.bottomMass x p ≤ b := by
  constructor
  · intro hb p hp
    obtain ⟨w, hw, he⟩ := d.exists_mem_partialWeights_bottomMass_eq x hp
    obtain ⟨hw0, hwd, hsum⟩ := mem_partialWeights.mp hw
    apply le_trans _ hb
    rw [he, ← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib, expect_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hw0 i)).trans
      (mul_le_mul_of_nonneg_right (hwd i) (le_max_right _ 0))
  · intro h
    have hu : d.probEvent {i | x i < z} ≤ d.probEvent {i | x i ≤ z} :=
      d.probEvent_mono (by
        intro i hi
        change x i < z at hi
        change x i ≤ z
        exact hi.le)
    have hh := h _ ⟨d.probEvent_nonneg {i | x i < z}, d.probEvent_le_one _⟩
    rw [d.bottomMass_cutoff_eq x le_rfl hu, sub_sub_cancel] at hh
    exact hh

/-- Nonnegative transfers can bring everyone to the poverty line within budget exactly
when the budget covers the aggregate gap of every bottom fraction of the population. -/
theorem incomeFloor_feasible_iff (income : α → ℝ) (line budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧ (∀ i, line ≤ income i + pay i) ∧
      d.expect pay ≤ budget) ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, p * line - d.bottomMass income p ≤ budget := by
  rw [← shortfall_le_iff]
  constructor
  · rintro ⟨pay, h0, hfloor, hb⟩
    refine (d.expect_mono _ pay fun i ↦ max_le ?_ (h0 i)).trans hb
    linarith only [hfloor i]
  · intro hb
    refine ⟨fun i ↦ max (line - income i) 0, fun i ↦ le_max_right _ _, fun i ↦ ?_, hb⟩
    linarith only [le_max_left (line - income i) (0 : ℝ)]

/-- The expected indemnity fits a premium exactly when every upper fraction of losses,
net of its deductible bill, fits that premium. Negating losses selects the upper tail. -/
theorem deductible_covered_iff (loss : α → ℝ) (deductible premium : ℝ) :
    d.expect (fun i ↦ max (loss i - deductible) 0) ≤ premium ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        -d.bottomMass (fun i ↦ -loss i) p - p * deductible ≤ premium := by
  have hneg (i : α) : -deductible - -loss i = loss i - deductible := by linarith
  have htail (p x : ℝ) : p * -deductible - x = -x - p * deductible := by
    rw [mul_neg]
    linarith
  simpa only [hneg, htail] using
    shortfall_le_iff d (fun i ↦ -loss i) (-deductible) premium

end MathEconLib.Probability.FinDist.Examples
