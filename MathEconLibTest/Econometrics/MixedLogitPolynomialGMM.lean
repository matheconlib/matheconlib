/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitPolynomialGMM
import Mathlib.Tactic.NormNum

/-!
# Feasibility checks for polynomial GMM minimization

For the linear objective on `[0,1]`, zero is a feasible global minimizer.
The point `-1` passes every candidate comparison but lies outside the interval.
-/

open MathEconLib.Examples.Econometrics.MixedLogitPolynomialGMM

public section

namespace MathEconLibTest.Econometrics.MixedLogitPolynomialGMM

/-- Coefficients giving the linear objective `w ↦ w`. -/
def linearObjective : Quadratic := Quadratic.mk 0 1 0 0 0 0

example : (0 : ℝ) ∈ Set.Icc 0 1 ∧
    IsMinOn linearObjective.quartic (Set.Icc 0 1) 0 := by
  apply linearObjective.global_of_candidate_comparison 1 0 (by norm_num) (by norm_num)
  intro w hw _
  simpa [linearObjective, Quadratic.quartic] using hw.1

example : (∀ w ∈ Set.Icc (0 : ℝ) 1,
    w = 0 ∨ w = 1 ∨ linearObjective.cubic w = 0 →
      linearObjective.quartic (-1) ≤ linearObjective.quartic w) ∧
    (-1 : ℝ) ∉ Set.Icc 0 1 := by
  constructor
  · intro w hw _
    have h : (-1 : ℝ) ≤ w := (by norm_num : (-1 : ℝ) ≤ 0).trans hw.1
    simpa [linearObjective, Quadratic.quartic] using h
  · norm_num

end MathEconLibTest.Econometrics.MixedLogitPolynomialGMM
