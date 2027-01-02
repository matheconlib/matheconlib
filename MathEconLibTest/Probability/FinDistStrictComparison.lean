/-
Copyright (c) 2026 Yuanhongde Wang, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang, Tetsuya Kaji
-/
import MathEconLib

/-!
# Strict comparison of expectations on the support

The signature uses the same order assumptions as `FinDist.expect_mono_of_support`.
Applying it twice allows both the state law and the benchmark to depend on the plan.
-/

open MathEconLib.Probability

variable {α : Type*} [Fintype α]

example {V : Type*} [AddCommMonoid V] [Module ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (d : FinDist α) {f g : α → V} (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.expect f < d.expect g ↔ ∃ a ∈ d.support, f a < g a :=
  d.expect_lt_expect_iff_of_le_on_support h

-- The inner law and the benchmark may depend on the plan.
private theorem varyingLaw {P V : Type*} [Fintype P] [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (plans : FinDist P) (d : P → FinDist α) (pay benchmark : P → α → V)
    (cap : ∀ p ∈ plans.support, ∀ a ∈ (d p).support, pay p a ≤ benchmark p a) :
    plans.expect (fun p ↦ (d p).expect (pay p)) <
        plans.expect (fun p ↦ (d p).expect (benchmark p)) ↔
      ∃ p ∈ plans.support, ∃ a ∈ (d p).support, pay p a < benchmark p a :=
  (plans.expect_lt_expect_iff_of_le_on_support fun p hp ↦
    (d p).expect_mono_of_support _ _ (cap p hp)).trans <|
  exists_congr fun p ↦ and_congr_right fun hp ↦
    (d p).expect_lt_expect_iff_of_le_on_support (cap p hp)

-- With a common state law and benchmark, the outer benchmark expectation is constant.
private theorem expect_plan_lt_iff_exists_shortfall {P : Type*} [Fintype P]
    (d : FinDist α) (plans : FinDist P) (pay : P → α → ℝ) (benchmark : α → ℝ)
    (cap : ∀ p ∈ plans.support, ∀ a ∈ d.support, pay p a ≤ benchmark a) :
    plans.expect (fun p ↦ d.expect (pay p)) < d.expect benchmark ↔
      ∃ p ∈ plans.support, ∃ a ∈ d.support, pay p a < benchmark a := by
  rw [← plans.expect_const (d.expect benchmark)]
  exact varyingLaw plans (fun _ ↦ d) pay (fun _ ↦ benchmark) cap

-- The state witnessing the shortfall can vary by plan.
example {P : Type*} [Fintype P]
    (d : FinDist α) (plans : FinDist P) (pay : P → α → ℝ) (benchmark : α → ℝ)
    (cap : ∀ p ∈ plans.support, ∀ a ∈ d.support, pay p a ≤ benchmark a)
    (miss : ∀ p ∈ plans.support, ∃ a ∈ d.support, pay p a < benchmark a) :
    plans.expect (fun p ↦ d.expect (pay p)) < d.expect benchmark := by
  obtain ⟨p, hp⟩ := plans.exists_pmf_pos
  have hmem : p ∈ plans.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  exact (expect_plan_lt_iff_exists_shortfall d plans pay benchmark cap).mpr
    ⟨p, hmem, miss p hmem⟩
