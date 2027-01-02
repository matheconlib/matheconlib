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

section Targeting

variable {S : Type*} (label : α → S) (income : α → ℝ) (line : ℝ)

/-- Largest individual shortfall among households sharing a recorded label.
The floor is guaranteed even to households of zero probability. -/
noncomputable def groupPayment (i : α) : ℝ := by
  classical
  exact (Finset.univ.filter fun j ↦ label j = label i).sup'
    ⟨i, by simp⟩ (fun j ↦ max (line - income j) 0)

private theorem payment_le_iff (i : α) (c : ℝ) :
    groupPayment label income line i ≤ c ↔
      ∀ j, label j = label i → max (line - income j) 0 ≤ c := by
  classical
  unfold groupPayment
  constructor
  · intro h j hj
    apply le_trans _ h
    have hm : j ∈ Finset.univ.filter (fun a ↦ label a = label i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.le_sup' (fun a ↦ max (line - income a) 0) hm
  · intro h
    refine Finset.sup'_le _ _ ?_
    intro j hj
    exact h j (Finset.mem_filter.mp hj).2

private theorem gap_le_payment (i : α) :
    max (line - income i) 0 ≤ groupPayment label income line i :=
  (payment_le_iff label income line i _).mp le_rfl i rfl

/-- The extra per-capita budget due to observing only the label. -/
noncomputable def targetingCost : ℝ :=
  d.expect fun i ↦ groupPayment label income line i - max (line - income i) 0

/-- The least feasible group budget equals the individual budget plus expected excess
payments. Equal labels must receive equal transfers. -/
theorem groupFloor_feasible_iff (budget : ℝ) :
    (∃ pay : α → ℝ, (∀ i j, label i = label j → pay i = pay j) ∧
      (∀ i, 0 ≤ pay i) ∧ (∀ i, line ≤ income i + pay i) ∧ d.expect pay ≤ budget) ↔
      d.expect (fun i ↦ max (line - income i) 0) +
        targetingCost d label income line ≤ budget := by
  rw [targetingCost, expect_sub, add_comm _ (_ - _), sub_add_cancel]
  constructor
  · rintro ⟨pay, hsame, h0, hf, hb⟩
    refine (d.expect_mono _ pay ?_).trans hb
    intro i
    apply (payment_le_iff label income line i _).mpr
    intro j hj
    rw [← hsame j i hj]
    exact max_le (by linarith only [hf j]) (h0 j)
  · intro hb
    refine ⟨groupPayment label income line, ?_, ?_, ?_, hb⟩
    · intro i j hij
      apply le_antisymm
      · exact (payment_le_iff label income line i _).mpr fun k hk ↦
          (payment_le_iff label income line j _).mp le_rfl k (hk.trans hij)
      · exact (payment_le_iff label income line j _).mpr fun k hk ↦
          (payment_le_iff label income line i _).mp le_rfl k (hk.trans hij.symm)
    · exact fun i ↦ (le_max_right _ _).trans (gap_le_payment label income line i)
    · intro i
      have h := (le_max_left _ _).trans (gap_le_payment label income line i)
      linarith only [h]

/-- Finer administrative information can only reduce the extra cost. -/
theorem targetingCost_le_of_refines {T : Type*} (fine : α → T)
    (href : ∀ i j, fine i = fine j → label i = label j) :
    targetingCost d fine income line ≤ targetingCost d label income line := by
  unfold targetingCost
  refine d.expect_mono _ _ fun i ↦ sub_le_sub ?_ le_rfl
  exact (payment_le_iff fine income line i _).mpr fun j hj ↦
    (payment_le_iff label income line i _).mp le_rfl j (href j i hj)

/-- Free targeting requires each positive-weight household to have a maximal
shortfall in its group. With full support this means equal shortfalls within groups. -/
theorem targetingCost_eq_zero_iff :
    targetingCost d label income line = 0 ↔
      ∀ i, 0 < d.pmf i → ∀ j, label j = label i →
        max (line - income j) 0 ≤ max (line - income i) 0 := by
  let excess := fun i ↦ groupPayment label income line i - max (line - income i) 0
  have hn (i : α) : 0 ≤ excess i := sub_nonneg.mpr (gap_le_payment label income line i)
  change d.expect excess = 0 ↔ _
  rw [expect_eq_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ smul_nonneg (d.nonneg i) (hn i))]
  constructor
  · intro h i hi
    have hz := (smul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
    exact (payment_le_iff label income line i _).mp (sub_eq_zero.mp hz).le
  · intro h i _
    rcases eq_or_lt_of_le (d.nonneg i) with hi | hi
    · rw [← hi, zero_smul]
    · have hz : excess i = 0 :=
        sub_eq_zero.mpr (le_antisymm ((payment_le_iff label income line i _).mpr
          (h i hi)) (gap_le_payment label income line i))
      rw [hz, smul_zero]

end Targeting

end MathEconLib.Probability.FinDist.Examples
