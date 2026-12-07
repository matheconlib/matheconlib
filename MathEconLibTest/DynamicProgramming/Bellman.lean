/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for the finite deterministic Bellman operator. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal Function

variable {S A : Type*} [Fintype S] (D : FiniteDecisionProblem S A)

example (β : ℝ≥0) (v w : S → ℝ) :
    ‖D.bellman β v - D.bellman β w‖ ≤ (β : ℝ) * ‖v - w‖ :=
  D.norm_bellman_sub_le β v w

example (β : ℝ≥0) (hβ : β < 1) : ContractingWith β (D.bellman β) :=
  D.bellman_contractingWith β hβ

example (β : ℝ≥0) (hβ : β < 1) :
    D.bellman β (D.valueFunction β hβ) = D.valueFunction β hβ :=
  D.bellman_valueFunction β hβ

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (hv : D.bellman β v = v) :
    v = D.valueFunction β hβ :=
  D.eq_valueFunction β hβ hv

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) :
    ‖v - D.valueFunction β hβ‖ ≤ ‖v - D.bellman β v‖ / (1 - (β : ℝ)) :=
  D.norm_sub_valueFunction_le β hβ v

example (β : ℝ≥0) (hβ : β < 1) (v : S → ℝ) (n : ℕ) :
    ‖(D.bellman β)^[n] v - D.valueFunction β hβ‖ ≤
      ‖v - D.bellman β v‖ * (β : ℝ) ^ n / (1 - (β : ℝ)) :=
  D.norm_iterate_sub_valueFunction_le β hβ v n
