/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
public import MathEconLib.Probability.FinDist.ShortfallThreshold
import Mathlib.Tactic.Linarith

/-!
# Income floors and insurance deductibles

The same lower-tail test prices two policies on a finite population. A transfer agency can
observe income and target households without administrative costs. An insurer observes losses
and pays the entire excess above the deductible. Budgets are expectations per person or policy.
Neither calculation assumes equal weights or rules out ties at the threshold.

The inverse problems use the same finite threshold. An affordable income floor
may be negative. A deductible must be nonnegative, so a generous premium can
leave room in the claims budget even at the smallest deductible.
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

/-- The highest income floor is the negative of the threshold for negated income.
The targeted payments that fill the gaps at this floor spend the whole budget. -/
theorem isGreatest_incomeFloor (income : α → ℝ) (budget : ℝ) (hb : 0 ≤ budget) :
    IsGreatest {line | ∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧ (∀ i, line ≤ income i + pay i) ∧
      d.expect pay ≤ budget} (-d.shortfallThreshold (-income) budget) ∧
    d.expect (fun i ↦ max (-d.shortfallThreshold (-income) budget - income i) 0) = budget := by
  have hline (line : ℝ) :
      (∃ pay : α → ℝ, (∀ i, 0 ≤ pay i) ∧ (∀ i, line ≤ income i + pay i) ∧
        d.expect pay ≤ budget) ↔ line ≤ -d.shortfallThreshold (-income) budget := by
    rw [incomeFloor_feasible_iff, ← shortfall_le_iff]
    have h := d.expect_excess_le_iff (-income) budget (-line) hb
    conv_rhs => rw [← neg_le_neg_iff, neg_neg]
    simpa only [Pi.neg_apply, neg_sub_neg] using h
  refine ⟨⟨(hline _).mpr le_rfl, fun line h ↦ (hline line).mp h⟩, ?_⟩
  simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm] using
    d.expect_excess_threshold (-income) budget hb

/-- Clamp the signed threshold at zero to obtain the smallest nonnegative deductible
whose expected claims fit the premium. -/
theorem isLeast_deductible (loss : α → ℝ) (premium : ℝ) (hp : 0 ≤ premium) :
    IsLeast {k | 0 ≤ k ∧ d.expect (fun i ↦ max (loss i - k) 0) ≤ premium}
      (max 0 (d.shortfallThreshold loss premium)) := by
  refine ⟨⟨le_max_left _ _, (d.expect_excess_le_iff loss premium _ hp).mpr (le_max_right _ _)⟩, ?_⟩
  exact fun k hk ↦ max_le hk.1 ((d.expect_excess_le_iff loss premium k hp).mp hk.2)

-- Raising a constant income of −3 by one unit leaves the best floor below zero.
example : -d.shortfallThreshold (-(fun _ ↦ (-3 : ℝ))) 1 = -2 := by
  have h := (isGreatest_incomeFloor d (fun _ ↦ -3) 1 zero_le_one).2
  rw [expect_const, max_def] at h
  split_ifs at h <;> linarith

-- Coverage at a zero deductible can cost strictly less than the premium.
example :
    IsLeast {k : ℝ | 0 ≤ k ∧ d.expect (fun _ ↦ max (1 - k) 0) ≤ 2} 0 ∧
      d.expect (fun _ ↦ max ((1 : ℝ) - 0) 0) < 2 := by
  have hp : (0 : ℝ) ≤ 2 := by linarith
  have h := isLeast_deductible d (fun _ ↦ 1) 2 hp
  have hslack : d.expect (fun _ ↦ max ((1 : ℝ) - 0) 0) < 2 := by
    rw [expect_const, sub_zero, max_eq_left zero_le_one]
    exact one_lt_two
  rw [max_eq_left ((d.expect_excess_le_iff (fun _ ↦ 1) 2 0 hp).mp hslack.le)] at h
  exact ⟨h, hslack⟩

end MathEconLib.Probability.FinDist.Examples
