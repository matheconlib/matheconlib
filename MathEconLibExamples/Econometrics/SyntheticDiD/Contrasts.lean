/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic

/-!
# Convex donor and date comparisons

A researcher can specify both sets of weights directly. Every contrast is a
weighted average of elementary comparisons on the fixed donor × pre-date list.
These identities require neither fitted weights nor a sampling model.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- Exchange the order of two finite probability averages with fixed weights. -/
theorem exchange_expect {X J : Type*} [Fintype X] [Fintype J]
    (u : FinDist X) (v : FinDist J) (f : X → J → ℝ) :
    u.expect (fun i ↦ v.expect (f i)) = v.expect (fun j ↦ u.expect (fun i ↦ f i j)) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- The estimate using a single pre date, holding the donor weights fixed. -/
noncomputable def timePayoff (Y : Panel C I B A) (b : B) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ Y (.inr i) (.inl b))) -
  (ω.expect (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a))) -
    ω.expect (fun c ↦ Y (.inl c) (.inl b)))

/-- The estimate using a single donor, holding the time weights fixed. -/
noncomputable def unitPayoff (Y : Panel C I B A) (c : C) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ l.expect (fun b ↦ Y (.inr i) (.inl b)))) -
  (π.expect (fun a ↦ Y (.inl c) (.inr a)) - l.expect (fun b ↦ Y (.inl c) (.inl b)))

theorem contrast_eq_time (Y : Panel C I B A) :
    contrast ω ν l π Y = l.expect (timePayoff ω ν π Y) := by
  unfold contrast timePayoff
  rw [exchange_expect ν l (fun i b ↦ Y (.inr i) (.inl b)),
    exchange_expect ω l (fun c b ↦ Y (.inl c) (.inl b))]
  simp only [expect_sub', FinDist.expect_const]

theorem contrast_eq_unit (Y : Panel C I B A) :
    contrast ω ν l π Y = ω.expect (unitPayoff ν l π Y) := by
  unfold contrast unitPayoff
  simp only [expect_sub', FinDist.expect_const]

/-- Use one donor and one pre date. The treated and post populations stay fixed. -/
noncomputable def cellPayoff (Y : Panel C I B A) (j : C × B) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ Y (.inr i) (.inl j.2))) -
  (π.expect (fun a ↦ Y (.inl j.1) (.inr a)) - Y (.inl j.1) (.inl j.2))

/-- Decompose a synthetic contrast over the original comparison list. -/
theorem contrast_eq_cells (Y : Panel C I B A) :
    contrast ω ν l π Y =
      ω.expect (fun c ↦ l.expect (fun b ↦ cellPayoff ν π Y (c, b))) := by
  rw [contrast_eq_unit]
  unfold unitPayoff cellPayoff
  rw [exchange_expect ν l (fun i b ↦ Y (.inr i) (.inl b))]
  simp only [expect_sub', FinDist.expect_const]

section
variable (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A)

/-- With fixed donors, a bound survives arbitrary time weighting exactly when
it survives putting all weight on each pre-treatment date in turn. -/
theorem all_time_weights_iff (ω : FinDist C) (lo hi : ℝ) :
    (∀ l : FinDist B, contrast ω ν l π Y ∈ Set.Icc lo hi) ↔
      ∀ b : B, timePayoff ω ν π Y b ∈ Set.Icc lo hi := by
  classical
  constructor
  · intro h b
    simpa only [contrast_eq_time, FinDist.expect_pure] using h (FinDist.pure b)
  · intro h l
    rw [contrast_eq_time]
    exact ⟨(l.expect_const lo).symm.le.trans (l.expect_mono _ _ fun b ↦ (h b).1),
      (l.expect_mono _ _ fun b ↦ (h b).2).trans (l.expect_const hi).le⟩

end

end MathEconLib.Examples.Econometrics.SyntheticDiD
