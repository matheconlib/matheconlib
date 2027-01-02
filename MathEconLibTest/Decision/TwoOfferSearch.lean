/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public interface and boundary cases for the two-employer threshold. -/

set_option linter.privateModule false

open MathEconLib.Decision.TwoOfferSearch MathEconLib.Probability

example (order : OrderRule) (a b : Bool → ℝ) :
    coinMean (fun i j ↦ max (a i) (b j)) ≤ 2 * coinMean (realized order a b) :=
  coinMean_half_le order a b

example {A B : Type*} [Fintype A] [Fintype B] (p : FinDist A) (q : FinDist B)
    (u : A → ℝ) (v : B → ℝ) (order : OrderRule) :
    (p.expect fun a ↦ q.expect fun b ↦ max (u a) (v b)) ≤ 2 * expectedWage p q u v order :=
  oneSample_half_le p q u v order

/-- Equal constant wages attain the bound. A strict wage-only threshold would pay zero. -/
example : expectedWage (FinDist.pure ()) (FinDist.pure ()) (fun _ ↦ 6) (fun _ ↦ 6)
    (fun _ _ _ _ ↦ true) = 3 := by
  norm_num [expectedWage, FinDist.expect_pure, coinMean, realized, pair, earnings,
    qualifies, card, wage, Prod.Lex.lt_iff, show ¬(true < false) by decide]

/-- The order may depend on both live indices. The second employer pays zero. -/
example : expectedWage (FinDist.pure ()) (FinDist.pure ()) (fun _ ↦ 8) (fun _ ↦ 0)
    (fun _ _ i j ↦ i && j) = 4 := by
  norm_num [expectedWage, FinDist.expect_pure, coinMean, realized, pair, earnings,
    qualifies, card, wage, Prod.Lex.lt_iff, show ¬(true < false) by decide]
