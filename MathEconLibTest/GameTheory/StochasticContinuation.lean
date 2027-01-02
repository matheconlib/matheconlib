/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import MathEconLibExamples.GameTheory.MatchingPennies
import Mathlib.Tactic.NormNum

/-!
# Stationary independent profiles and continuation

The active state persists when actions match and otherwise becomes exhausted.
At action-zero probability two thirds for both players, expected reward is 13/9
and continuation at value two has expectation 10/9. Discount one half gives total two.
These tests do not assert equilibrium.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory
open MathEconLibExamples.GameTheory.MatchingPennies
open scoped BigOperators

namespace MathEconLibTest.GameTheory.StochasticContinuation

private noncomputable def rows (s : Fin 2) (a : Fin 2 → Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if s = 0 ∧ a 0 = a 1 then 0 else 1)

private def reward (s : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if s = 0 ∧ a 0 = a 1 then if a 0 = 0 then 2 else 5 else 0

private def value (s : Fin 2) : ℝ := if s = 0 then 2 else 0

private noncomputable def actionLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨2 / 3, by constructor <;> norm_num⟩
    (FinDist.pure 0) (FinDist.pure 1)

private noncomputable def profile (_ : Fin 2) (_ : Fin 2) : FinDist (Fin 2) :=
  actionLaw

private lemma mass_zero : actionLaw 0 = 2 / 3 := by
  change actionLaw.pmf 0 = 2 / 3
  rw [actionLaw, FinDist.mixture_pmf, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

private lemma mass_one : actionLaw 1 = 1 / 3 := by
  change actionLaw.pmf 1 = 1 / 3
  rw [actionLaw, FinDist.mixture_pmf,
    FinDist.pure_pmf_of_ne (by decide : (0 : Fin 2) ≠ 1), FinDist.pure_pmf_self]
  norm_num

private lemma retention :
    (StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) rows profile 0).pmf 0 = 5 / 9 := by
  rw [StrategicGame.mixedTransitionRow, FinDist.finMixture_pmf]
  change (∑ a : Fin 2 → Fin 2, (∏ i, actionLaw.pmf (a i)) * (rows 0 a).pmf 0) = _
  rw [sum_action_profile]
  norm_num [Fin.prod_univ_two, rows, FinDist.pure_pmf, heads, tails] ;
    rw [mass_zero, mass_one]; norm_num

private lemma immediate :
    (FinDist.productD (profile 0)).expect (reward 0) = 13 / 9 := by
  rw [FinDist.expect_eq_sum]
  change (∑ a : Fin 2 → Fin 2, (∏ i, actionLaw.pmf (a i)) * reward 0 a) = _
  rw [sum_action_profile]
  norm_num [Fin.prod_univ_two, reward, heads, tails] ;
    rw [mass_zero, mass_one]; norm_num

private lemma continuation :
    (StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) rows profile 0).expect value =
      10 / 9 := by
  rw [FinDist.expect_eq_sum, Fin.sum_univ_two]
  change (StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) rows profile 0).pmf 0 *
    value 0 + (StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) rows profile 0).pmf 1 *
    value 1 = _
  rw [retention]
  norm_num [value]

/-- The actual agreed two-state example applies the named continuation theorem. -/
example :
    (FinDist.productD (profile 0)).expect
      (fun a ↦ reward 0 a + (1 / 2 : ℝ) * (rows 0 a).expect value) = 2 := by
  rw [StrategicGame.expect_discountedContinuation (A := fun _ _ ↦ Fin 2)
    rows profile reward 0 (1 / 2) value, immediate, continuation]
  norm_num

/-- View the same one-stage continuation payoff as an existing zero-sum strategic game. -/
private noncomputable def continuationGame : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff i a :=
    if i = 0 then reward 0 a + (1 / 2 : ℝ) * (rows 0 a).expect value
    else -(reward 0 a + (1 / 2 : ℝ) * (rows 0 a).expect value)

/-- The actual strategic-game payoff API gives the same total at the same mixed profile. -/
example : continuationGame.finiteExpectedPayoff 0 (profile 0) = 2 := by
  have hpay : continuationGame.payoff 0 =
      fun a ↦ reward 0 a + (1 / 2 : ℝ) * (rows 0 a).expect value := by
    funext a
    simp [continuationGame]
  rw [StrategicGame.finiteExpectedPayoff_eq_discountedContinuation
    (A := fun _ _ ↦ Fin 2) rows profile reward 0 (1 / 2) value continuationGame 0 hpay,
    immediate, continuation]
  norm_num

/-- A pure independent profile selects the transition row at its joint action. -/
example (s : Fin 2) (a : Fin 2 → Fin 2) :
    StrategicGame.mixedTransitionRow (A := fun _ _ ↦ Fin 2) rows
      (fun _ i ↦ FinDist.pure (a i)) s = rows s a := by
  rw [StrategicGame.mixedTransitionRow, FinDist.productD_pure, FinDist.finMixture_pure_left]

/-- A pure profile gives its immediate payoff plus discounted continuation. -/
example (a : Fin 2 → Fin 2) :
    continuationGame.finiteExpectedPayoff 0 (fun i ↦ FinDist.pure (a i)) =
      reward 0 a + (1 / 2 : ℝ) * (rows 0 a).expect value := by
  unfold StrategicGame.finiteExpectedPayoff
  rw [FinDist.productD_pure, FinDist.expect_pure]
  simp [continuationGame]

-- Audit the dependencies of the three public bridge theorems in CI.
#print axioms StrategicGame.expect_mixedTransitionRow
#print axioms StrategicGame.expect_discountedContinuation
#print axioms StrategicGame.finiteExpectedPayoff_eq_discountedContinuation

end MathEconLibTest.GameTheory.StochasticContinuation
