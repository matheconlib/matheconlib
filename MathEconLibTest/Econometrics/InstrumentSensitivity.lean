/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples.Econometrics.InstrumentSensitivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A redundant instrument label and the sharp first-stage radius -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.InstrumentSensitivity

private def z : Fin 4 → Fin 3 := ![0, 0, 1, 1]
private def d : Fin 4 → Fin 3 := ![0, 1, 1, 2]
private noncomputable def p : FinDist (Fin 4) :=
  ⟨![1/8, 1/8, 3/8, 3/8], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩

private lemma mass (i : Fin 4) : p i = ![(1:ℝ)/8, 1/8, 3/8, 3/8] i := rfl

example : moments p z ![3, -1, 1, 5] = moments p z (![2, 0, 6] ∘ d) := by
  funext i
  fin_cases i <;> norm_num [moments, mass, d, z, Fin.sum_univ_succ]

example : p.expect (fun i ↦ (![(-8 : ℝ), 8/3, 0] (z i)) * ![3, -1, 1, 5] i) = 4 := by
  norm_num [FinDist.expect, z, mass, Fin.sum_univ_succ]

example (j : Fin 3) : joint p z d 2 j = 0 := by
  apply unused
  intro i hi
  fin_cases i <;> simp [z] at hi

example (r : ℝ) : |(1 : ℝ) / (1 / 100) - 0| ≤ r / |(1 : ℝ) / 100| ↔ |1 - 0 * (1 / 100 : ℝ)| ≤ r :=
  wald_radius_iff _ _ _ _ (by norm_num)
