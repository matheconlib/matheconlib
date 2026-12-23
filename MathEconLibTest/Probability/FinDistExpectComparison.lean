/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib

/-!
# Comparing real expectations on the support

The pins use the public umbrella. A gain at one outcome strictly changes its point-mass
expectation, while the other point mass ignores that gain.
-/

open MathEconLib.Probability

namespace FinDistExpectComparisonTest

universe u

example : ∀ {α : Type u} [Fintype α] (d : FinDist α) (f g : α → ℝ),
    (∀ a ∈ d.support, f a ≤ g a) →
    (d.expect f < d.expect g ↔ ∃ a ∈ d.support, f a < g a) :=
  @FinDist.expect_lt_iff_of_le_on_support.{u}

example : ∀ {α : Type u} [Fintype α] (d : FinDist α) (f g : α → ℝ),
    (∀ a ∈ d.support, f a ≤ g a) →
    (d.expect f = d.expect g ↔ ∀ a ∈ d.support, f a = g a) :=
  @FinDist.expect_eq_iff_of_le_on_support.{u}

private noncomputable def gain (x : Bool) : ℝ := if x then 1 else 0

private theorem gain_nonneg (x : Bool) : 0 ≤ gain x := by
  cases x <;> norm_num [gain]

private theorem mem_pure_support (a x : Bool) :
    x ∈ (FinDist.pure a).support ↔ x = a := by
  cases a <;> cases x <;> norm_num [FinDist.support, FinDist.pure_pmf]

example (a : Bool) :
    (FinDist.pure a).expect (fun _ ↦ (0 : ℝ)) < (FinDist.pure a).expect gain ↔ a = true := by
  rw [(FinDist.pure a).expect_lt_iff_of_le_on_support _ _ (fun x _ ↦ gain_nonneg x)]
  cases a <;> simp [mem_pure_support, gain]

example (a : Bool) :
    (FinDist.pure a).expect (fun _ ↦ (0 : ℝ)) = (FinDist.pure a).expect gain ↔ a = false := by
  rw [(FinDist.pure a).expect_eq_iff_of_le_on_support _ _ (fun x _ ↦ gain_nonneg x)]
  cases a <;> simp [mem_pure_support, gain]

end FinDistExpectComparisonTest
