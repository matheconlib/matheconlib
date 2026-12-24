/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public signatures and wage forecast examples for binary decision loss. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

section Pins

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

example (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) :
    decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
      ∑ z, min
        (∑ y, (M y).pmf z * max (signalPayoff π P u y true - signalPayoff π P u y false) 0)
        (∑ y, (M y).pmf z * max (signalPayoff π P u y false - signalPayoff π P u y true) 0) :=
  decisionValue_sub_garble_eq_sum_min π P u M

example (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u < decisionValue π P u ↔
      ∃ z, (∃ y, 0 < (M y).pmf z ∧ signalPayoff π P u y false < signalPayoff π P u y true) ∧
        (∃ y, 0 < (M y).pmf z ∧ signalPayoff π P u y true < signalPayoff π P u y false) :=
  decisionValue_garble_lt_iff π P u M

end Pins

private def wage (offer : ℝ) (wait high : Bool) : ℝ :=
  if wait then (if high then 9 else 1) else offer

private noncomputable def pool (_ : Bool) : FinDist Bool := FinDist.pure false

/-- Pooling destroys the option to wait only for the high wage. The other output is unused. -/
example : decisionValue FinDist.uniform FinDist.pure (wage 4) -
    decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) pool) (wage 4) =
      3 / 2 := by
  rw [decisionValue_sub_garble_eq_sum_min]
  norm_num [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, FinDist.pure_pmf,
    wage, pool, max_def, min_def]

/-- A standing offer equal to the low wage creates a tie, so pooling is harmless. -/
example : decisionValue FinDist.uniform FinDist.pure (wage 1) -
    decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) pool) (wage 1) =
      0 := by
  rw [decisionValue_sub_garble_eq_sum_min]
  norm_num [signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, FinDist.pure_pmf,
    wage, pool, max_def, min_def]

private noncomputable def erase (y : Bool) : FinDist (Option Bool) :=
  FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure none) (FinDist.pure (some y))

/-- Independent erasure with probability one half halves the loss. -/
example : decisionValue FinDist.uniform FinDist.pure (wage 4) -
    decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) erase) (wage 4) =
      3 / 4 := by
  rw [decisionValue_sub_garble_eq_sum_min]
  simp only [signalPayoff, Fintype.sum_option, Fintype.sum_bool, FinDist.uniform_pmf,
    erase, FinDist.mixture_pmf, FinDist.pure_pmf, wage]
  norm_num [max_def, min_def]

example : decisionValue FinDist.uniform (fun y ↦ FinDist.finMixture (FinDist.pure y) pool)
    (wage 4) < decisionValue FinDist.uniform FinDist.pure (wage 4) := by
  rw [decisionValue_garble_lt_iff]
  refine ⟨false, ⟨true, ?_, ?_⟩, ⟨false, ?_, ?_⟩⟩ <;>
    norm_num [pool, signalPayoff, Fintype.sum_bool, FinDist.uniform_pmf, FinDist.pure_pmf, wage]
