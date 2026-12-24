/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-! Public signatures and checks for buying a finer signal after a first screen. -/

set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

section Pins

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
variable (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (M : Y → FinDist Z)

example (loss mass : Z → ℝ) (fee : ℝ) :
    reviewGain loss mass fee (buyReview loss mass fee) =
      ∑ z, max (loss z - mass z * fee) 0 :=
  reviewGain_buyReview loss mass fee

example (loss mass : Z → ℝ) (fee : ℝ) (buy : Z → Bool) :
    reviewGain loss mass fee buy ≤ reviewGain loss mass fee (buyReview loss mass fee) :=
  reviewGain_le loss mass fee buy

example (loss mass : Z → ℝ) (fee : ℝ) (buy : Z → Bool) :
    reviewGain loss mass fee buy = reviewGain loss mass fee (buyReview loss mass fee) ↔
      ∀ z, if buy z then mass z * fee ≤ loss z else loss z ≤ mass z * fee :=
  reviewGain_eq_iff loss mass fee buy

example (z : Z) :
    reviewMass π P M z = ∑ θ, π.pmf θ * (FinDist.finMixture (P θ) M).pmf z :=
  reviewMass_eq π P M z

example (z : Z) : 0 ≤ reviewLoss π P u M z :=
  reviewLoss_nonneg π P u M z

example :
    ∑ z, reviewLoss π P u M z =
      decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u :=
  sum_reviewLoss π P u M

example (z : Z) (h : reviewMass π P M z = 0) :
    reviewLoss π P u M z = 0 :=
  reviewLoss_null π P u M z h

example (fee : ℝ) (buy : Z → Bool) :
    reviewedValue π P u M fee buy -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
    reviewGain (reviewLoss π P u M) (reviewMass π P M) fee buy :=
  reviewedValue_sub π P u M fee buy

example (fee : ℝ) (buy : Z → Bool) :
    let L := reviewLoss π P u M
    let m := reviewMass π P M
    let gain := reviewedValue π P u M fee buy -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u
    let best := ∑ z, max (L z - m z * fee) 0
    gain ≤ best ∧ (gain = best ↔ ∀ z, if buy z then m z * fee ≤ L z else L z ≤ m z * fee) :=
  reviewedValue_optimal π P u M fee buy

example (fee : ℝ) :
    let L := reviewLoss π P u M
    let m := reviewMass π P M
    reviewedValue π P u M fee (buyReview L m fee) -
      decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
      ∑ z, max (L z - m z * fee) 0 :=
  reviewedValue_attained π P u M fee

end Pins

-- A rare report warrants review even though its weighted loss is below the fee.
example : buyReview (fun _ : Unit ↦ 2) (fun _ ↦ 1 / 10) 10 () = true := by
  norm_num [buyReview]

-- A null report never triggers the strict rule, even at a zero fee.
example : buyReview (fun _ : Unit ↦ 0) (fun _ ↦ 0) 0 () = false := by
  simp [buyReview]

-- Two equally likely states. Choosing the matching action pays 6 or 4.
private def matchPay (a s : Bool) : ℝ := if a = s then (if s then 6 else 4) else 0

private theorem bestBool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    cases a <;> simp
  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
      (Finset.le_sup' f (Finset.mem_univ true))

-- An independent fair screen leaves one unit of recoverable gain at each output.
-- Reviewing both at a fee of one raises expected payoff by one in total.
private noncomputable def screen (_ : Bool) : FinDist Bool := FinDist.uniform

example :
    let L := reviewLoss FinDist.uniform FinDist.pure matchPay screen
    let m := reviewMass FinDist.uniform FinDist.pure screen
    reviewedValue FinDist.uniform FinDist.pure matchPay screen 1 (buyReview L m 1) -
      decisionValue FinDist.uniform
        (fun y ↦ FinDist.finMixture (FinDist.pure y) screen) matchPay = 1 := by
  dsimp only
  refine (reviewedValue_attained FinDist.uniform FinDist.pure matchPay screen 1).trans ?_
  simp only [reviewLoss, reportValue, reviewMass, bestBool, signalPayoff, matchPay,
    screen, Fintype.sum_bool, FinDist.finMixture_pmf, FinDist.uniform_pmf, FinDist.pure_pmf]
  norm_num

-- No review can recover positive value on an impossible report.
example : reviewLoss FinDist.uniform FinDist.pure matchPay
    (fun _ ↦ FinDist.pure false) true = 0 := by
  apply reviewLoss_null
  apply Finset.sum_eq_zero
  intro y _
  rw [FinDist.pure_pmf_of_ne (by decide : false ≠ true), zero_mul]
