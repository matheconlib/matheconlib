/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Finite total variation of events through the public import
-/

set_option linter.privateModule false

open MathEconLib.Probability

variable {α : Type*} [Fintype α]

example (p q : FinDist α) (A : Set α) [DecidablePred (· ∈ A)] :
    |p.probEvent A - q.probEvent A| ≤ p.tv q :=
  p.abs_probEvent_sub_le_tv q A

open scoped Classical in
example (p q : FinDist α) :
    p.probEvent {x | q.pmf x < p.pmf x} - q.probEvent {x | q.pmf x < p.pmf x} = p.tv q :=
  p.probEvent_pmf_lt_sub_eq_tv q

/-- An event distinguishing two point masses forces their TV distance to be at least one. -/
example : 1 ≤ (FinDist.pure (0 : Fin 2)).tv (FinDist.pure 1) := by
  classical
  let A : Set (Fin 2) := {0}
  have mass (d : FinDist (Fin 2)) : d.probEvent A = d.pmf 0 := by
    rw [FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two]
    change (if (0 : Fin 2) ∈ A then d.pmf 0 else 0) +
      (if (1 : Fin 2) ∈ A then d.pmf 1 else 0) = d.pmf 0
    have h₀ : (0 : Fin 2) ∈ A := Set.mem_singleton _
    have h₁ : (1 : Fin 2) ∉ A := show (1 : Fin 2) ≠ 0 by decide
    rw [ite_eq_left h₀, ite_eq_right h₁, add_zero]
  have h := (FinDist.pure (0 : Fin 2)).abs_probEvent_sub_le_tv (FinDist.pure 1) A
  rw [mass _, mass _, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, abs_one] at h
  exact h
