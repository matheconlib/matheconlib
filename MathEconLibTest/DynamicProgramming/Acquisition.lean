/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Buying a forecast to improve tomorrow's state. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.DynamicProgramming.Acquisition
open MathEconLib.Probability NNReal

noncomputable section

variable {S A B : Type*} [Fintype S] (F : Model S A) (P : Model S B)
  (fee : S → ℝ) (β : ℝ≥0) (hβ : β < 1)

example :
    valueFunction (optional F P fee) β hβ = valueFunction F β hβ ↔
      ∀ s, premium F P β (valueFunction F β hβ) s ≤ fee s :=
  never_buy_iff F P fee β hβ

example (c : ℝ) :
    valueFunction (optional F P (fun _ ↦ c)) β hβ = valueFunction (subscription P c) β hβ ↔
      ∀ s, c ≤ premium F P β (valueFunction P β hβ) s :=
  always_buy_iff F P β hβ c

-- The return today is fixed by the current state. Correctly predicting a
-- fair draw delivers one unit tomorrow, regardless of the current state.
private def game {Y : Type} [Fintype Y] (channel : Bool → FinDist Y) :
    Model Bool (Y → Bool) :=
  signalMenu (fun _ ↦ FinDist.uniform) (fun s _ _ ↦ if s then 1 else 0)
    (fun _ t a ↦ FinDist.pure (t == a)) (fun _ ↦ channel)

private def blind := game (fun _ ↦ FinDist.pure ())
private def informed := game (fun t ↦ FinDist.pure t)
private def trial (x : ℝ) (s : Bool) := (if s then 1 else 0) + x

private theorem free_step (x : ℝ) (s : Bool) :
    bellman blind (1/2) (trial x) s = trial ((x + 1/2)/2) s := by
  obtain ⟨r, _, e⟩ := attained blind (1/2) (trial x) s
  rw [e]
  simp only [score, blind, game, signalMenu, FinDist.expect_finMixture, FinDist.expect_pure]
  cases h : r () <;> norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool,
    trial] <;> ring

private theorem paid_step (x : ℝ) (s : Bool) :
    bellman informed (1/2) (trial x) s = trial ((x + 1)/2) s := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro r _
    simp only [score, informed, game, signalMenu, FinDist.expect_finMixture, FinDist.expect_pure]
    norm_num [FinDist.expect_eq_sum, FinDist.uniform_pmf, Fintype.sum_bool, trial]
    cases r true <;> cases r false <;> norm_num <;> linarith
  · refine le_trans ?_ (score_le_bellman informed _ _ _ (a := id)
      (by simp [informed, game, signalMenu]))
    norm_num [score, informed, game, signalMenu, FinDist.expect_finMixture,
      FinDist.expect_pure, FinDist.expect_const, trial]
    linarith

private theorem free_value : valueFunction blind (1/2) (by norm_num) = trial (1/2) := by
  symm
  apply (contracts blind (1/2) (by norm_num)).fixedPoint_unique
  funext s
  rw [free_step]
  norm_num

private theorem paid_value : valueFunction informed (1/2) (by norm_num) = trial 1 := by
  symm
  apply (contracts informed (1/2) (by norm_num)).fixedPoint_unique
  funext s
  rw [paid_step]
  norm_num

-- The exact per-use cutoff is 1/4. Both regimes are optimal at equality.
example (c : ℝ) :
    valueFunction (optional blind informed (fun _ ↦ c)) (1/2) (by norm_num) =
      valueFunction blind (1/2) (by norm_num) ↔ 1/4 ≤ c := by
  rw [never_buy_iff, free_value]
  simp only [premium, paid_step, free_step, trial, add_sub_add_left_eq_sub]
  norm_num

example (c : ℝ) :
    valueFunction (optional blind informed (fun _ ↦ c)) (1/2) (by norm_num) =
      valueFunction (subscription informed c) (1/2) (by norm_num) ↔ c ≤ 1/4 := by
  rw [always_buy_iff, paid_value]
  simp only [premium, paid_step, free_step, trial, add_sub_add_left_eq_sub]
  norm_num

example (s : Bool) (k : ℝ) :
    valueFunction blind (1/2) (by norm_num) s ≤
      valueFunction (subscription informed (1/8)) (1/2) (by norm_num) s - k ↔ k ≤ 1/4 := by
  rw [installation_iff, free_value, paid_value]
  norm_num [trial, add_sub_add_left_eq_sub]

end
