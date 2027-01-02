/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.TailMoments
import Mathlib.Tactic.NormNum

/-! Two-point sharpness of the moment bound, including full tail mass. -/

namespace MathEconLibTest.TailMoments

open MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation
open MathEconLibExamples.TailMoments

public noncomputable section

theorem pure_variance {S : Type*} [Fintype S] [DecidableEq S] (i : S) (x : S → ℝ) :
    cov (FinDist.pure i) x x = 0 := by
  rw [variance_eq, FinDist.expect_pure, FinDist.expect_pure, sub_self]
  norm_num

/-- A high loss of one with prior mass τ attains the moment bound. -/
theorem sharp (τ : ℝ) (hτ : 0 < τ) (hu : τ ≤ 1) :
    ∃ (p q : FinDist Bool) (x : Bool → ℝ),
      (∀ i, τ * q.pmf i ≤ p.pmf i) ∧
      (∀ r : FinDist Bool, (∀ i, τ * r.pmf i ≤ p.pmf i) → r.expect x ≤ q.expect x) ∧
      τ * (q.expect x - p.expect x) ^ 2 = (1 - τ) * cov p x x := by
  let q : FinDist Bool := FinDist.pure true
  let r : FinDist Bool := FinDist.pure false
  let p := FinDist.mixture ⟨τ, hτ.le, hu⟩ q r
  let x := fun b : Bool ↦ if b then (1 : ℝ) else 0
  have hq : q.expect x = 1 := by simp [q, x, FinDist.expect_pure]
  have hr : r.expect x = 0 := by simp [r, x, FinDist.expect_pure]
  have hp : p.expect x = τ := by
    simp only [p, FinDist.expect_mixture, smul_eq_mul, hq, hr, mul_one, mul_zero, add_zero]
  have hv : cov p x x = τ * (1 - τ) := by
    have h := mixture_variance (⟨τ, hτ.le, hu⟩ : unitInterval) q r x
    change cov p x x = _ at h
    have hqv : cov q x x = 0 := pure_variance true x
    have hrv : cov r x x = 0 := pure_variance false x
    simpa only [hqv, hrv, hq, hr, mul_zero, zero_add, sub_zero, one_pow, mul_one] using h
  refine ⟨p, q, x, ?_, ?_, ?_⟩
  · intro i
    change τ * q.pmf i ≤ τ * q.pmf i + (1 - τ) * r.pmf i
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (r.nonneg i))
  · intro z _
    rw [hq]
    have h := z.expect_mono x (fun _ ↦ (1 : ℝ)) (fun i ↦ by cases i <;> simp [x])
    rwa [FinDist.expect_const] at h
  · rw [hq, hp, hv]
    ring

end
end MathEconLibTest.TailMoments
