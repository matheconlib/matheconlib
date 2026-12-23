/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum

/-!
# Stationary evaluation with three players

A pure three-player profile selects the transition row at its joint action. In a one-state
game with reward one and discount one half, the value is two. At discount one the recursion
has two different solutions, so the strict bound `β < 1` cannot be dropped from uniqueness.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.GameTheory NNReal

namespace MathEconLibTest.GameTheory.StationaryEvaluation

private noncomputable def rows (s : Fin 2) (a : Fin 3 → Fin 2) : FinDist (Fin 2) :=
  FinDist.pure (if a 0 = a 2 then s else 1)

/-- A pure three-player profile selects the transition row at its joint action. -/
example (s : Fin 2) (a : Fin 3 → Fin 2) :
    StrategicGame.StationaryEvaluation.row (I := Fin 3) (A := fun _ _ ↦ Fin 2) rows
      (fun _ i ↦ FinDist.pure (a i)) s = rows s a := by
  rw [StrategicGame.StationaryEvaluation.row, FinDist.productD_pure,
    FinDist.finMixture_pure_left]

private noncomputable def stay (_ : Unit) (_ : Fin 3 → Unit) : FinDist Unit := FinDist.pure ()

private noncomputable def still (_ : Unit) (_ : Fin 3) : FinDist Unit := FinDist.pure ()

private def half : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma half_lt_one : half < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change (1 / 2 : ℝ) < 1
  norm_num

/-- Reward one forever at discount one half is worth two. -/
example :
    StrategicGame.StationaryEvaluation.value (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
      (fun _ _ ↦ 1) half half_lt_one = fun _ ↦ 2 := by
  have h : StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay
      still (fun _ _ ↦ 1) half (fun _ ↦ 2) = fun _ ↦ 2 := by
    funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const]
    change (1 : ℝ) + (1 / 2 : ℝ) * 2 = 2
    norm_num
  exact (StrategicGame.StationaryEvaluation.eq_value_of_step_eq _ _ _ _ half_lt_one h).symm

/-- At discount one, zero reward is solved by both the zero table and the one table. -/
example :
    StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 0) 1 (fun _ ↦ 0) = (fun _ ↦ 0) ∧
      StrategicGame.StationaryEvaluation.step (I := Fin 3) (A := fun _ _ ↦ Unit) stay still
        (fun _ _ ↦ 0) 1 (fun _ ↦ 1) = (fun _ ↦ 1) ∧
      (fun _ ↦ (0 : ℝ)) ≠ (fun (_ : Unit) ↦ (1 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, NNReal.coe_one,
      one_mul, mul_zero, zero_add]
  · funext s
    simp only [StrategicGame.StationaryEvaluation.step, FinDist.expect_const, NNReal.coe_one,
      one_mul, mul_zero, zero_add]
  · intro h
    have := congrFun h ()
    norm_num at this

-- Audit the dependencies of the public declarations in CI.
#print axioms StrategicGame.StationaryEvaluation.expect_discountedContinuation
#print axioms StrategicGame.StationaryEvaluation.step_contractingWith
#print axioms StrategicGame.StationaryEvaluation.eq_value_of_step_eq
#print axioms StrategicGame.StationaryEvaluation.dist_value_le
#print axioms StrategicGame.StationaryEvaluation.row_eq_mixedTransitionRow

end MathEconLibTest.GameTheory.StationaryEvaluation
