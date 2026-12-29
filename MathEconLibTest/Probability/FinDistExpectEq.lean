/-
Copyright (c) 2026 Victor Xiao, FinanceLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor Xiao, FinanceLib contributors
-/
module

import MathEconLib

/-!
# Equality of expectations for ordered payoffs

The order assumption and the conclusion are local to the support. In particular, the
payoffs may be ordered in the opposite direction at an outcome of probability zero.
-/

open MathEconLib.Probability

example {α V : Type*} [Fintype α] [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (d : FinDist α) {f g : α → V} (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.expect f = d.expect g ↔ ∀ a ∈ d.support, f a = g a :=
  d.expect_eq_expect_iff_of_le_on_support h

/-- Strict comparison under a partial order, suggested by Svyable in PR #953. -/
example {α V : Type*} [Fintype α] [AddCommMonoid V] [Module ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]
    (d : FinDist α) {f g : α → V} (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.expect f < d.expect g ↔ ∃ a ∈ d.support, f a < g a := by
  rw [lt_iff_le_and_ne, and_iff_right (d.expect_mono_of_support f g h),
    ne_eq, d.expect_eq_expect_iff_of_le_on_support h]
  push Not
  exact exists_congr fun a ↦ and_congr_right fun ha ↦ (lt_iff_le_and_ne.trans
    (and_iff_right (h a ha))).symm

example {α : Type*} [Fintype α] (d : FinDist α) {f g : α → Fin 2 → ℝ}
    (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.expect f = d.expect g ↔ ∀ a ∈ d.support, f a = g a :=
  d.expect_eq_expect_iff_of_le_on_support h

example :
    let f : Bool → ℝ := fun a ↦ if a then 1 else 0
    (FinDist.pure false).expect f = (FinDist.pure false).expect (fun _ ↦ 0) ∧ 0 < f true := by
  intro f
  refine ⟨?_, by simp [f]⟩
  rw [FinDist.expect_eq_expect_iff_of_le_on_support]
  · simp [FinDist.support_pure, f]
  · simp [FinDist.support_pure, f]

/-- A zero second moment forces a payoff to vanish at each outcome of positive mass. -/
example {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ) :
    d.expect (fun a ↦ f a ^ 2) = 0 ↔ ∀ a ∈ d.support, f a = 0 := by
  have h := d.expect_eq_expect_iff_of_le_on_support
    (f := fun _ ↦ 0) (g := fun a ↦ f a ^ 2) (fun _ _ ↦ sq_nonneg _)
  simpa only [FinDist.expect_const, eq_comm (a := (0 : ℝ)), sq_eq_zero_iff] using h
