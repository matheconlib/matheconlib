/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import MathEconLib

/-!
# Expectation of a difference through the public import

Compile-time pin for `FinDist.expect_sub`, reached only through the public root `MathEconLib`. The
pin is stated for an arbitrary real module `V`, so narrowing the module-valued signature fails the
build. The examples apply it to a vector-valued payoff, in the reverse direction used for payoff
gains, and to a concrete real-valued gain.
-/

open MathEconLib.Probability

variable {α : Type*} [Fintype α] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Pin -/

example (d : FinDist α) (f g : α → V) :
    d.expect (fun a ↦ f a - g a) = d.expect f - d.expect g :=
  FinDist.expect_sub d f g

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
