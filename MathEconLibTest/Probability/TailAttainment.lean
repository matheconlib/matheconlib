/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TailAttainment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact finite threshold controls, including a null high-loss state and
two portfolios with equal mean and variance but different tail optima. -/

namespace MathEconLibTest.TailAttainment

open MathEconLib.Probability
open FinDist

public noncomputable section

private def bern (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : FinDist Bool :=
  ⟨fun b ↦ if b then t else 1 - t, by
    constructor
    · intro b
      cases b
      · exact sub_nonneg.mpr h₁
      · exact h₀
    · rw [Fintype.sum_bool]
      simp⟩

private theorem expect_bern (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (f : Bool → ℝ) :
    (bern t h₀ h₁).expect f = t * f true + (1 - t) * f false := by
  rw [expect_eq_sum, Fintype.sum_bool]; rfl


/-- Equal mean and variance need not imply equal upper-tail optimal values.
At mass one half, the symmetric risk has value one, the asymmetric risk
value one half. Every stated tail value is attained by a capped law. -/
theorem equal_moments_distinct_tail :
    ∃ (p₁ p₂ q₁ q₂ : FinDist Bool) (x₁ x₂ : Bool → ℝ),
      p₁.expect x₁ = 0 ∧ p₂.expect x₂ = 0 ∧
      p₁.expect (fun i ↦ (x₁ i - p₁.expect x₁) ^ 2) = 1 ∧
      p₂.expect (fun i ↦ (x₂ i - p₂.expect x₂) ^ 2) = 1 ∧
      (∀ i, (1 / 2 : ℝ) * q₁.pmf i ≤ p₁.pmf i) ∧
      (∀ i, (1 / 2 : ℝ) * q₂.pmf i ≤ p₂.pmf i) ∧
      q₁.expect x₁ = 1 ∧ q₂.expect x₂ = 1 / 2 ∧
      (∀ r : FinDist Bool, (∀ i, (1 / 2 : ℝ) * r.pmf i ≤ p₁.pmf i) →
        r.expect x₁ ≤ 1) ∧
      (∀ r : FinDist Bool, (∀ i, (1 / 2 : ℝ) * r.pmf i ≤ p₂.pmf i) →
        r.expect x₂ ≤ 1 / 2) := by
  let p₁ := bern (1 / 2) (by norm_num) (by norm_num)
  let p₂ := bern (1 / 5) (by norm_num) (by norm_num)
  let q₁ := bern 1 (by norm_num) (by norm_num)
  let q₂ := bern (2 / 5) (by norm_num) (by norm_num)
  let x₁ := fun b : Bool ↦ if b then (1 : ℝ) else -1
  let x₂ := fun b : Bool ↦ if b then (2 : ℝ) else -(1 / 2)
  refine ⟨p₁, p₂, q₁, q₂, x₁, x₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [p₁, x₁, expect_bern]
  · norm_num [p₂, x₂, expect_bern]
  · norm_num [p₁, x₁, expect_bern]
  · norm_num [p₂, x₂, expect_bern]
  · intro b
    change (1 / 2 : ℝ) * (if b then 1 else 1 - 1) ≤ (if b then 1 / 2 else 1 - 1 / 2)
    cases b <;> norm_num
  · intro b
    change (1 / 2 : ℝ) * (if b then 2 / 5 else 1 - 2 / 5) ≤ (if b then 1 / 5 else 1 - 1 / 5)
    cases b <;> norm_num
  · norm_num [q₁, x₁, expect_bern]
  · norm_num [q₂, x₂, expect_bern]
  · intro r _
    have h := r.expect_mono x₁ (fun _ ↦ (1 : ℝ)) (fun i ↦ by cases i <;> norm_num [x₁])
    rwa [expect_const] at h
  · intro r hr
    have ht : r.pmf true ≤ (2 / 5 : ℝ) := by
      have h := hr true
      change (1 / 2 : ℝ) * r.pmf true ≤ 1 / 5 at h
      linarith
    have hs := r.sum_one
    rw [Fintype.sum_bool] at hs
    rw [expect_eq_sum, Fintype.sum_bool]
    change r.pmf true * 2 + r.pmf false * -(1 / 2) ≤ 1 / 2
    linarith


/-- A loss at a zero-probability state cannot enter a capped tail. -/
theorem null_high_state :
    ∃ i : Bool, ∃ q : FinDist Bool,
      q.pmf true = 0 ∧ q.expect (fun b ↦ if b then (100 : ℝ) else 0) = 0 ∧
      q.expect (fun b ↦ if b then (100 : ℝ) else 0) =
        (if i then (100 : ℝ) else 0) +
          (FinDist.pure false).expect (fun b ↦
            max 0 ((if b then (100 : ℝ) else 0) - if i then 100 else 0)) / (1 / 2) := by
  let p : FinDist Bool := FinDist.pure false
  let x := fun b : Bool ↦ if b then (100 : ℝ) else 0
  obtain ⟨i, q, _, hc, he, _, _⟩ := tail_threshold_attained p x (1 / 2) (by norm_num) (by norm_num)
  have h := hc true
  rw [show p.pmf true = 0 from FinDist.pure_pmf_of_ne (by decide : false ≠ true)] at h
  have hz : q.pmf true = 0 := by linarith only [h, q.nonneg true]
  have hs := q.sum_one
  rw [Fintype.sum_bool, hz] at hs
  simp only [zero_add] at hs
  have hq : q = FinDist.pure false := FinDist.eq_pure_of_pmf_eq_one hs
  refine ⟨i, q, hz, ?_, he⟩
  simp [hq, FinDist.expect_pure]

end
end MathEconLibTest.TailAttainment
