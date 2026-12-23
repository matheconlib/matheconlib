/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public signatures and a three-project example where pairwise agreement is insufficient. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

section Pins

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (M : Y → FinDist Z)

example (rule : Z → A) :
    decisionValue π P u - rulePayoff π (fun θ ↦ FinDist.finMixture (P θ) M) u rule =
      ∑ z, ∑ y, (M y).pmf z * (Finset.univ.sup' Finset.univ_nonempty
        (signalPayoff π P u y) - signalPayoff π P u y (rule z)) :=
  decisionValue_sub_rulePayoff_garble π P u M rule

example : decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u ↔
    ∀ z, ∃ a, ∀ y, 0 < (M y).pmf z → ∀ b, signalPayoff π P u y b ≤ signalPayoff π P u y a :=
  decisionValue_garble_eq_iff π P u M

end Pins

/-- The report identifies the unique failed project. Either alternative earns one. -/
private def profit (a y : Fin 3) : ℝ := if a = y then 0 else 1

private theorem joint (y a : Fin 3) :
    signalPayoff FinDist.uniform FinDist.pure profit y a = if a = y then 0 else 1 / 3 := by
  rw [signalPayoff, Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · rw [FinDist.pure_pmf_self, FinDist.uniform_pmf, profit]
    split <;> norm_num
  · intro x _ h
    rw [FinDist.pure_pmf_of_ne h, mul_zero, zero_mul]

/-- Every pair of reports shares an optimal project. -/
example (i j : Fin 3) : ∃ a, ∀ y, y = i ∨ y = j → ∀ b,
    signalPayoff FinDist.uniform FinDist.pure profit y b ≤
      signalPayoff FinDist.uniform FinDist.pure profit y a := by
  have h : ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨a, hi, hj⟩ := h i j
  refine ⟨a, ?_⟩
  intro y hy b
  have ha : a ≠ y := by rcases hy with rfl | rfl <;> assumption
  rw [joint, joint, ite_eq_right ha]
  split <;> norm_num

/-- Pooling all three reports strictly reduces profit despite pairwise agreement. -/
example : decisionValue (FinDist.uniform (α := Fin 3))
    (fun y ↦ FinDist.finMixture (FinDist.pure y) (fun _ ↦ FinDist.pure ())) profit <
    decisionValue FinDist.uniform FinDist.pure profit := by
  apply lt_of_le_of_ne (decisionValue_garble_le _ _ _ _)
  rw [Ne, decisionValue_garble_eq_iff]
  intro h
  obtain ⟨a, ha⟩ := h ()
  obtain ⟨b, hb⟩ := exists_ne a
  have bad := ha a (by simp) b
  rw [joint, joint, ite_eq_right hb, ite_eq_left rfl] at bad
  norm_num at bad
