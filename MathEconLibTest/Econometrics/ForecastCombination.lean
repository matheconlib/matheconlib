/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.ForecastCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Forecast combination with duplicate and biased forecasts

Identical forecasts make every split optimal. A zero covariance matrix can hide a strictly
inferior forecast. With three forecasts the support condition verifies an optimum that combines
two forecasts and excludes the third.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.ForecastCombination

namespace ForecastCombinationTest

-- The forecasts agree in every state, so even a singular matrix admits an exact certificate.
example {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (z : Ω → ℝ) (w : FinDist Bool) :
    gap p (fun _ ↦ z) w = 0 := by
  rw [← forall_mse_le_iff_gap_eq_zero]
  intro v
  simp [mse, FinDist.expect_const]

private def biased (i : Bool) (_ : Unit) : ℝ := if i then 1 else 0

-- Both centered errors vanish. Their raw mean squared errors differ.
example (p : FinDist Unit) :
    (∀ i s, biased i s - p.expect (biased i) = 0) ∧
      mse p biased (FinDist.pure false) = 0 ∧ mse p biased (FinDist.pure true) = 1 := by
  constructor
  · intro i s
    change biased i s - p.expect (fun _ ↦ biased i s) = 0
    rw [FinDist.expect_const, sub_self]
  · simp [biased, mse, FinDist.expect_pure, FinDist.expect_const]

-- The candidate that puts all weight on the biased forecast has a strictly positive gap.
example (p : FinDist Unit) : gap p biased (FinDist.pure true) = 2 := by
  have h : (⨅ i, (secondMoment p biased).mulVec (FinDist.pure true).pmf i) = 0 := by
    refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow false).trans ?_) (le_ciInf ?_)
    · simp [secondMoment, Matrix.mulVec, dotProduct, biased, FinDist.expect_const]
    · intro i
      cases i <;> norm_num [secondMoment, Matrix.mulVec, dotProduct, biased, FinDist.expect_const,
        Fintype.sum_bool, FinDist.pure_pmf]
  rw [gap, h]
  norm_num [mse, biased, FinDist.expect_pure, FinDist.expect_const]

private def errors (i : Fin 3) (s : Bool) : ℝ :=
  if i = 0 then (if s then 2 else 0) else if i = 1 then (if s then 0 else 2) else 2

private noncomputable def blend : FinDist (Fin 3) :=
  FinDist.mixture ⟨1 / 2, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 1)

-- A half-and-half blend has error one in each state. The excluded forecast has error two.
example : ∀ v, mse FinDist.uniform errors blend ≤ mse FinDist.uniform errors v := by
  rw [forall_mse_le_iff_support]
  intro i
  fin_cases i <;>
    norm_num [mse, secondMoment, errors, blend, FinDist.expect_eq_sum, -FinDist.pmf_eq_coe,
      FinDist.uniform_pmf, FinDist.mixture_pmf, FinDist.pure_pmf, Fintype.sum_bool,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul]

end ForecastCombinationTest
