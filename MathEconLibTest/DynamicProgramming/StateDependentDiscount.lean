/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public-interface pins for state-dependent discounting. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming NNReal

variable {S A : Type*} [Fintype S] (D : FiniteMarkovDecisionProblem S A)

example (β : S → ℝ≥0) (s : S) : D.discountBound β 1 s = (β s : ℝ) :=
  D.discountBound_one β s

example (n : ℕ) (s : S) : D.discountBound (fun _ => 1) n s = 1 :=
  D.discountBound_eq_one_of_eq_one n s

example {β : S → ℝ≥0} {β₀ : ℝ≥0} (hβ₀ : β₀ < 1) (hβ : ∀ s, β s ≤ β₀) :
    D.EventualDiscounting β :=
  D.eventualDiscounting_of_forall_le hβ₀ hβ

example (β : S → ℝ≥0) (n : ℕ) (v w : S → ℝ) (s : S) :
    |(D.bellmanSD β)^[n] v s - (D.bellmanSD β)^[n] w s| ≤
      D.discountBound β n s * ‖v - w‖ :=
  D.abs_iterate_bellmanSD_sub_le β n v w s

example {β : S → ℝ≥0} (h : D.EventualDiscounting β) :
    ∃ n : ℕ, ∃ κ : ℝ≥0, κ < 1 ∧ ContractingWith κ ((D.bellmanSD β)^[n]) :=
  D.contractingWith_iterate_of_eventualDiscounting h

example {β : S → ℝ≥0} (h : D.EventualDiscounting β) :
    ∃! v : S → ℝ, D.bellmanSD β v = v :=
  D.existsUnique_fixedPoint_of_eventualDiscounting h

example [DecidableEq S] (π : S → A) (β : S → ℝ≥0) (n : ℕ) (s : S) :
    D.policyDiscountBound π β n s =
      ∑ s', (D.discountMatrix π β ^ n) s s' :=
  D.policyDiscountBound_eq_rowSum π β n s

example {π : S → A} (hπ : D.IsFeasiblePolicy π) (β : S → ℝ≥0)
    (n : ℕ) (s : S) :
    D.policyDiscountBound π β n s ≤ D.discountBound β n s :=
  D.policyDiscountBound_le_discountBound hπ β n s
