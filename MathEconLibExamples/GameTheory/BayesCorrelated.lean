/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Correlated
public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Private recommendations in finite games

In the decision problem below every constant action earns one and following earns two. Changing
only the first recommendation raises the payoff to five halves. A second example uses a correlated
joint draw for two players in a coordination game. A third keeps the recommendation fixed and
reveals the payoff state through the player’s original signal.
-/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.GameTheory.BayesCorrelated MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.BayesCorrelated

private lemma expect_uniform_bool (f : Bool → ℝ) :
    FinDist.uniform.expect f = (f false + f true) / 2 := by
  simp only [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.card_bool, Fintype.sum_bool,
    smul_eq_mul, Nat.cast_ofNat]
  ring

namespace Decision

/-- Rows give payoffs to actions A, B, C in the left and right states, respectively. -/
def game (right : Bool) : StrategicGame Unit (fun _ ↦ Fin 3) ℝ where
  payoff _ a := (if right then ![0, 2, -1] else ![2, 0, 3]) (a ())

/-- The player's original signal is always false in both states. -/
def signals (_ : Bool) : FinDist (Unit → Bool) := FinDist.pure (fun _ ↦ false)

/-- Recommend the selected left-state action and recommend B in the right state. -/
def recommend (left : Fin 3) (right : Bool) (_ : Unit → Bool) : FinDist (Unit → Fin 3) :=
  FinDist.pure (fun _ ↦ if right then 1 else left)

private lemma payoff_eq (left : Fin 3) (d : Bool → Fin 3 → Fin 3) :
    (responseGame game FinDist.uniform signals (recommend left)).payoff () (fun _ ↦ d) =
      ((game false).payoff () (fun _ ↦ d false left) +
       (game true).payoff () (fun _ ↦ d false 1)) / 2 := by
  simp [responseGame_payoff, signals, recommend, expect_uniform_bool, FinDist.expect_pure]

private lemma slack_eq (left : Fin 3) (s : Bool) (r b : Fin 3) :
    obedienceSlack game FinDist.uniform signals (recommend left) () s r b =
      ((if false = s ∧ left = r then
          (game false).payoff () (fun _ ↦ left) - (game false).payoff () (fun _ ↦ b) else 0) +
       (if false = s ∧ (1 : Fin 3) = r then
          (game true).payoff () (fun _ ↦ 1) - (game true).payoff () (fun _ ↦ b) else 0)) / 2 := by
  simp [obedienceSlack_eq_expect, signals, recommend, expect_uniform_bool,
    FinDist.expect_pure, game]

/-- Following A on the left and B on the right earns two. -/
lemma follow_payoff :
    (responseGame game FinDist.uniform signals (recommend 0)).payoff () (fun _ _ r ↦ r) = 2 := by
  rw [payoff_eq]
  norm_num [game]

/-- Every recommendation-blind constant action earns one. -/
lemma constant_payoff (b : Fin 3) :
    (responseGame game FinDist.uniform signals (recommend 0)).payoff () (fun _ _ _ ↦ b) = 1 := by
  rw [payoff_eq]
  fin_cases b <;> norm_num [game]

/-- Switching only A to C earns five halves. -/
lemma contingent_payoff :
    (responseGame game FinDist.uniform signals (recommend 0)).payoff ()
      (fun _ _ r ↦ if r = 0 then 2 else r) = 5 / 2 := by
  rw [payoff_eq]
  norm_num [game]

/-- Following instead of switching from A to C loses one half in expectation. -/
lemma switch_slack : obedienceSlack game FinDist.uniform signals (recommend 0) () false 0 2 =
    -(1 / 2) := by
  rw [slack_eq]
  norm_num [game]

/-- The local inequality at A rules out obedience. -/
lemma not_isObedient : ¬ IsObedient game FinDist.uniform signals (recommend 0) := by
  intro h
  have h' := h () false 0 2
  rw [switch_slack] at h'
  norm_num at h'

/-- No deviation on the never-recommended action C changes payoff. -/
lemma null_recommendation_slack (s : Bool) (b : Fin 3) :
    obedienceSlack game FinDist.uniform signals (recommend 0) () s 2 b = 0 := by
  rw [slack_eq]
  norm_num

/-- Recommendation C has zero marginal probability in each state of the A/B rule. -/
lemma null_recommendation_mass (right : Bool) (t : Unit → Bool) :
    (recommend 0 right t).marginalD () 2 = 0 := by
  cases right <;> norm_num [recommend]

/-- The unused original signal has zero marginal probability in each state. -/
lemma null_signal_mass (right : Bool) : (signals right).marginalD () true = 0 := by
  simp [signals]

/-- Every comparison at the null original signal is zero for every left-state action. -/
lemma null_signal_slack (left r b : Fin 3) :
    obedienceSlack game FinDist.uniform signals (recommend left) () true r b = 0 := by
  apply obedienceSlack_eq_zero_of_observationMass_eq_zero
  simp [observationMass_eq_expect, signals, FinDist.expect_pure, expect_uniform_bool,
    recommend]

/-- On the null signal profile the mediator may choose any other normalized action law
without changing a single local gain. -/
lemma change_null_signal_row (other : Bool → FinDist (Unit → Fin 3)) (s : Bool) (r b : Fin 3) :
    obedienceSlack game FinDist.uniform signals
        (fun ω t ↦ if t () then other ω else recommend 0 ω t) () s r b =
      obedienceSlack game FinDist.uniform signals (recommend 0) () s r b := by
  simp [obedienceSlack_eq_expect, signals, FinDist.expect_pure]

/-- Recommending the statewise best actions C and B makes following a Nash equilibrium. -/
lemma efficient_follow_isNash :
    (responseGame game FinDist.uniform signals (recommend 2)).IsNash (fun _ _ r ↦ r) := by
  apply (isObedient_iff_isNash_follow ..).mp
  intro i s r b
  cases i
  rw [slack_eq]
  cases s <;> fin_cases r <;> fin_cases b <;> norm_num [game]

end Decision

namespace Coordination

/-- Both players get one when their actions match and zero otherwise. -/
def game (_ : Unit) : StrategicGame Bool (fun _ ↦ Bool) ℝ where
  payoff _ a := if a false = a true then 1 else 0

/-- The two-player action profile with first action `x` and second action `y`. -/
def profile (x y j : Bool) : Bool := if j then y else x

/-- With probability three quarters, choose a fair diagonal pair. Otherwise choose a fair
off-diagonal pair. -/
def joint : FinDist (Bool → Bool) :=
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  FinDist.mixture ⟨3 / 4, by constructor <;> norm_num⟩
    (FinDist.mixture half (FinDist.pure (profile false false)) (FinDist.pure (profile true true)))
    (FinDist.mixture half (FinDist.pure (profile false true)) (FinDist.pure (profile true false)))

private lemma expect_joint (f : (Bool → Bool) → ℝ) :
    joint.expect f = (3 * f (profile false false) + 3 * f (profile true true) +
      f (profile false true) + f (profile true false)) / 8 := by
  simp only [joint, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  ring

/-- Each player receives either recommendation with probability one half. -/
lemma uniform_marginals (i r : Bool) :
    joint.expect (fun a ↦ if a i = r then (1 : ℝ) else 0) = 1 / 2 := by
  rw [expect_joint]
  cases i <;> cases r <;> norm_num [profile]

/-- Each player sees only the unique original signal. -/
def signals (_ : Unit) : FinDist (Bool → Unit) := FinDist.pure (fun _ ↦ ())

/-- For each player and each recommendation, switching to the other action costs one quarter
in ex-ante payoff. -/
lemma local_slack (i r b : Bool) :
    obedienceSlack game (FinDist.pure ()) signals (fun _ _ ↦ joint) i () r b =
      if b = r then 0 else 1 / 4 := by
  cases i <;> cases r <;> cases b <;>
    norm_num [obedienceSlack_eq_expect, signals, FinDist.expect_pure, expect_joint, game, profile,
      Function.update_of_ne]

/-- Following is a Nash equilibrium of the game of private responses. -/
lemma follow_isNash :
    (responseGame game (FinDist.pure ()) signals (fun _ _ ↦ joint)).IsNash (fun _ _ r ↦ r) := by
  apply (isObedient_iff_isNash_follow ..).mp
  intro i s r b
  cases s
  rw [local_slack]
  split <;> norm_num

/-- Each player earns three quarters by following. -/
lemma follow_payoff (i : Bool) :
    (responseGame game (FinDist.pure ()) signals (fun _ _ ↦ joint)).payoff i (fun _ _ r ↦ r) =
      3 / 4 := by
  norm_num [responseGame_payoff, signals, FinDist.expect_pure, expect_joint, game, profile]

/-- Playing independently with the same individual probabilities yields a match half the time. -/
lemma independent_payoff (i : Bool) :
    (game ()).finiteExpectedPayoff i (fun _ ↦ FinDist.uniform) = 1 / 2 := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum, ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.prod_bool,
    Equiv.boolArrowEquivProd, game, smul_eq_mul]

/-- Observing the opponent's recommendation would allow either player to match it every time. -/
lemma payoff_copy_opponent (i : Bool) :
    joint.expect (fun a ↦ (game ()).payoff i (Function.update a i (a (!i)))) = 1 := by
  cases i <;> norm_num [expect_joint, game, profile, Function.update_of_ne]

end Coordination

namespace OriginalSignal

/-- The player's payoff is one if their action matches the state. -/
def game (ω : Bool) : StrategicGame Unit (fun _ ↦ Bool) ℝ where
  payoff _ a := if a () = ω then 1 else 0

/-- The original signal reveals the state. -/
def signals (ω : Bool) : FinDist (Unit → Bool) := FinDist.pure (fun _ ↦ ω)

/-- The recommendation is always false, in both states and on every signal profile. -/
def rule (_ : Bool) (_ : Unit → Bool) : FinDist (Unit → Bool) := FinDist.pure (fun _ ↦ false)

/-- Each signal occurs with probability one half together with the same recommendation. -/
lemma observation_mass (s : Bool) : observationMass FinDist.uniform signals rule () s false =
    1 / 2 := by
  cases s <;> norm_num [observationMass_eq_expect, expect_uniform_bool, signals, rule,
    FinDist.expect_pure]

/-- The weighted advantage of following over playing true has opposite signs at the two signals.
With two actions, following is uniquely optimal at false and switching is uniquely optimal at
true. -/
lemma switch_slack (s : Bool) :
    obedienceSlack game FinDist.uniform signals rule () s false true =
      if s then -(1 / 2) else 1 / 2 := by
  cases s <;> norm_num [obedienceSlack_eq_expect, expect_uniform_bool, signals, rule,
    FinDist.expect_pure, game]

/-- Given the same recommendation, the conditional payoff favors following exactly at false. -/
lemma conditional_switch_le_follow_iff (s : Bool) :
    let h : 0 < observationMass FinDist.uniform signals rule () s false := by
      rw [observation_mass]; norm_num
    conditionalPayoff game FinDist.uniform signals rule () s false true h ≤
      conditionalPayoff game FinDist.uniform signals rule () s false false h ↔ s = false := by
  dsimp only
  rw [← obedienceSlack_nonneg_iff_conditionalPayoff_le, switch_slack]
  cases s <;> norm_num

/-- Playing the original signal attains payoff one, an upper bound for every private response. -/
lemma signal_response_is_best (d : Bool → Bool → Bool) :
    (responseGame game FinDist.uniform signals rule).payoff () (fun _ ↦ d) ≤
      (responseGame game FinDist.uniform signals rule).payoff () (fun _ s _ ↦ s) ∧
    (responseGame game FinDist.uniform signals rule).payoff () (fun _ s _ ↦ s) = 1 := by
  cases hl : d false false <;> cases hr : d true false <;>
    norm_num [responseGame_payoff, expect_uniform_bool, signals, rule, FinDist.expect_pure,
      game, hl, hr]

end OriginalSignal

end MathEconLibExamples.GameTheory.BayesCorrelated
