/-
Copyright (c) 2026 Jingyuan Li, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li, Bo Cowgill
-/
module

public import MathEconLib

/-!
# Expected differences and weighted event flows through the public import

Through `MathEconLib`, pin `FinDist.expect_sub`, `FinDist.expect_indicator_sub_eq` and
`FinDist.expect_indicator_diff_sub_diff` for an arbitrary real module. The examples cover
vector payoffs, signed two-way flows and a wage change with constant membership.
-/

open MathEconLib.Probability

variable {α : Type*} [Fintype α] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Pins -/

example (d : FinDist α) (f g : α → V) :
    d.expect (fun a ↦ f a - g a) = d.expect f - d.expect g :=
  FinDist.expect_sub d f g

example (d : FinDist α) (e e' : Set α)
    [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')] (g g' : α → V) :
    (d.expect fun x ↦ if x ∈ e' then g' x else 0) -
      (d.expect fun x ↦ if x ∈ e then g x else 0) =
    (d.expect fun x ↦ if x ∉ e ∧ x ∈ e' then g' x else 0) -
      (d.expect fun x ↦ if x ∈ e ∧ x ∉ e' then g x else 0) +
      (d.expect fun x ↦ if x ∈ e ∧ x ∈ e' then g' x - g x else 0) :=
  d.expect_indicator_sub_eq e e' g g'

example (d : FinDist α) (e e' : Set α)
    [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')] (g : α → V) :
    (d.expect fun x ↦ if x ∉ e ∧ x ∈ e' then g x else 0) -
      (d.expect fun x ↦ if x ∈ e ∧ x ∉ e' then g x else 0) =
    (d.expect fun x ↦ if x ∈ e' then g x else 0) -
      (d.expect fun x ↦ if x ∈ e then g x else 0) :=
  d.expect_indicator_diff_sub_diff e e' g

/-! ### Client uses -/

/-- The module instances resolve at a vector-valued payoff through the public import. -/
example (d : FinDist α) (f g : α → ℝ × ℝ) :
    d.expect (fun a ↦ f a - g a) = d.expect f - d.expect g :=
  FinDist.expect_sub d f g

/-- A difference of expected payoffs is the expected payoff gain, the direction used to state a
deviation gain as a single expectation. -/
example (d : FinDist α) (u v : α → ℝ) :
    d.expect u - d.expect v = d.expect (fun a ↦ u a - v a) :=
  (FinDist.expect_sub d u v).symm

/-- Under the point mass at `true`, switching from a payoff of `2` to a payoff of `5` gains `3`.
The other state carries different payoffs, which the point mass ignores. -/
example :
    (FinDist.pure true).expect (fun b : Bool ↦ (if b then (5 : ℝ) else 3) - (if b then 2 else 1)) =
      3 := by
  rw [FinDist.expect_sub, FinDist.expect_pure, FinDist.expect_pure]
  norm_num

/-- Half the population enters with weight `3` and half leaves with weight `-1`. -/
example :
    let d : FinDist Bool := FinDist.uniform
    let e : Set Bool := {false}
    let e' : Set Bool := {true}
    let g : Bool → ℝ := fun b ↦ if b then 3 else -1
    (d.expect fun x ↦ if x ∉ e ∧ x ∈ e' then g x else 0) -
      (d.expect fun x ↦ if x ∈ e ∧ x ∉ e' then g x else 0) = 2 := by
  dsimp only
  rw [FinDist.expect_indicator_diff_sub_diff]
  norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]

/-- The same half of the population remains employed. A wage rise from 2 to 6 adds 2
to the population mean, with no entry or exit. -/
example :
    let d : FinDist Bool := FinDist.uniform
    let e : Set Bool := {true}
    (d.expect fun b ↦ if b ∈ e then (6 : ℝ) else 0) -
      (d.expect fun b ↦ if b ∈ e then (2 : ℝ) else 0) = 2 := by
  intro d e
  rw [d.expect_indicator_sub_eq e e (fun _ ↦ (2 : ℝ)) (fun _ ↦ 6)]
  norm_num [d, e, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]
