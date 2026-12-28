/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLibExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for bounds under selective observation -/

set_option linter.privateModule false

noncomputable section

open MathEconLib.Identification MathEconLib.Probability
open MathEconLib.Examples.Econometrics.LeeBounds

private def law (n a b c : ℝ) (h : 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ n + (a + b + c) = 1) :
    FinDist (Option (Fin 3)) :=
  ⟨fun y ↦ y.elim n ![a, b, c], by
    rintro (_ | i)
    · exact h.1
    · fin_cases i <;> simp [h], by simp [Fintype.sum_option, Fin.sum_univ_three, h]⟩

private theorem law_none {n a b c h} : law n a b c h none = n := rfl
private theorem law_some {n a b c h} (i : Fin 3) : law n a b c h (some i) = ![a, b, c] i := rfl

/-- Outcomes `-2`, `0`, and `2`. -/
private def f : Fin 3 → ℝ := ![-2, 0, 2]

/-- Three in ten are recorded without treatment, all with outcome zero. -/
private def untreated := law (7 / 10) 0 (3 / 10) 0 (by norm_num)
/-- Six in ten are recorded with treatment, with outcomes in proportion one to two to one. -/
private def treated := law (4 / 10) (3 / 20) (3 / 10) (3 / 20) (by norm_num)

private theorem share₀ : untreated.probEvent recorded = 3 / 10 := by
  norm_num [FinDist.probEvent_eq_sum_ite, Fintype.sum_option, Fin.sum_univ_three, recorded,
    untreated, law_some]

private theorem share₁ : treated.probEvent recorded = 3 / 5 := by
  norm_num [FinDist.probEvent_eq_sum_ite, Fintype.sum_option, Fin.sum_univ_three, recorded,
    treated, law_some]

private theorem cond_apply (q : FinDist (Option (Fin 3))) (h) (y : Option (Fin 3)) :
    q.conditionalOn recorded h y = if y.isSome then q y / q.probEvent recorded else 0 := by
  rw [FinDist.conditionalOn_apply]
  rcases y with _ | y
  · exact FinDist.condProb_eq_zero_of_notMem _ _ (by simp [recorded])
  · exact FinDist.condProb_eq_of_pos _ _ (by simp [recorded]) h

private theorem h0 : 0 < untreated.probEvent recorded := by rw [share₀]; norm_num
private theorem h1 : 0 < treated.probEvent recorded := by rw [share₁]; norm_num

private theorem cond_treated (y : Option (Fin 3)) :
    treated.conditionalOn recorded h1 y = y.elim 0 ![1 / 4, 1 / 2, 1 / 4] := by
  rw [cond_apply, share₁]
  rcases y with _ | i
  · rfl
  · fin_cases i <;> norm_num [treated, law_some]

private theorem cond_untreated (y : Option (Fin 3)) :
    untreated.conditionalOn recorded h0 y = y.elim 0 ![0, 1, 0] := by
  rw [cond_apply, share₀]
  rcases y with _ | i
  · rfl
  · fin_cases i <;> norm_num [untreated, law_some]

/-- Half of the recorded treated outcomes are kept, so the cutoff splits the atom at zero. The
difference in recorded means is zero, and the sign of the effect is not identified. -/
example : identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f)
    (untreated, treated) = Set.Icc (-1) 1 := by
  have hb : (treated.conditionalOn recorded h1).bottomMass (payoff f) (1 / 2) = -1 / 2 := by
    rw [FinDist.bottomMass_cutoff_eq _ (payoff f) (t := 0)]
    · norm_num [FinDist.expect_eq_sum, Fintype.sum_option, Fin.sum_univ_three, cond_treated,
        payoff, f]
    all_goals
      rw [FinDist.probEvent_eq_sum_ite]
      norm_num [Fintype.sum_option, Fin.sum_univ_three,
        cond_treated, payoff, f]
  have hm : (treated.conditionalOn recorded h1).expect (payoff f) = 0 := by
    norm_num [FinDist.expect_eq_sum, Fintype.sum_option, Fin.sum_univ_three, cond_treated,
      payoff, f]
  have hc : (untreated.conditionalOn recorded h0).expect (payoff f) = 0 := by
    norm_num [FinDist.expect_eq_sum, Fintype.sum_option, Fin.sum_univ_three, cond_untreated,
      payoff, f]
  have h := identifiedSet_alwaysEffect f (untreated, treated) h0
    (by change untreated.probEvent recorded ≤ treated.probEvent recorded
        rw [share₀, share₁]; norm_num)
  have hr : untreated.probEvent recorded / treated.probEvent recorded = 1 / 2 := by
    rw [share₀, share₁]; norm_num
  simp only [hr] at h
  rw [h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hb, hm, hc]
  norm_num

/-- With the arms exchanged, monotone selection is refuted. -/
example : identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f)
    (treated, untreated) = ∅ :=
  identifiedSet_eq_empty_of_lt f _ (by
    change untreated.probEvent recorded < treated.probEvent recorded
    rw [share₀, share₁]; norm_num)

section Pins

variable {Y : Type*} [Fintype Y] [DecidableEq Y] (g : Y → ℝ)
  (p : FinDist (Option Y) × FinDist (Option Y))

example (h0 : 0 < p.1.probEvent recorded)
    (h01 : p.1.probEvent recorded ≤ p.2.probEvent recorded) :
    let r := p.1.probEvent recorded / p.2.probEvent recorded
    let μ₀ := p.1.conditionalOn recorded h0
    let μ₁ := p.2.conditionalOn recorded (h0.trans_le h01)
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect g) p =
      Set.Icc (μ₁.bottomMass (payoff g) r / r - μ₀.expect (payoff g))
        ((μ₁.expect (payoff g) - μ₁.bottomMass (payoff g) (1 - r)) / r -
          μ₀.expect (payoff g)) :=
  identifiedSet_alwaysEffect g p h0 h01

example (h0 : 0 < p.1.probEvent recorded)
    (h : p.1.probEvent recorded = p.2.probEvent recorded) :
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect g) p =
      {(p.2.conditionalOn recorded (h ▸ h0)).expect (payoff g) -
        (p.1.conditionalOn recorded h0).expect (payoff g)} :=
  identifiedSet_alwaysEffect_of_eq g p h0 h

example (h : p.1.probEvent recorded = 0) :
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect g) p = ∅ :=
  identifiedSet_eq_empty_of_eq_zero g p h

end Pins
