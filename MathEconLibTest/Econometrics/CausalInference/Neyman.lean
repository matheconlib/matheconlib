/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.Econometrics.CausalInference.Neyman
import Mathlib.Tactic.NormNum

/-! # A balanced experiment with heterogeneous effects -/

set_option linter.privateModule false

open MathEconLib.CausalInference.Neyman MathEconLib.Probability.FinDist
open MathEconLib.Probability.FinDist.Permutation

private def s : Finset (Fin 4) := {0, 1}
private def x (i : Fin 4) : ℝ := i.val
private theorem hs : 1 < s.card := by decide
private theorem hc : 1 < sᶜ.card := by decide

private theorem vx : popCov x x = 5 / 3 := by
  norm_num [popCov, centered, Fin.sum_univ_succ, x]

example : uniform.expect (fun π ↦ error s x 0 π ^ 2) = 5 / 12 := by
  rw [differenceInMeans_variance s (by decide) (by decide), sub_zero, vx,
    show s.card = 2 by decide, show sᶜ.card = 2 by decide]
  norm_num [popCov, centered]

example : uniform.expect (estimate s x 0) -
    uniform.expect (fun π ↦ error s x 0 π ^ 2) = 5 / 12 := by
  rw [estimate_bias s hs hc, sub_zero, vx]
  norm_num

-- On this particular assignment the estimator falls below the squared error.
example : estimate s x 0 1 < error s x 0 1 ^ 2 := by
  rw [estimate, error, show sᶜ = ({2, 3} : Finset (Fin 4)) by decide]
  norm_num [sampleVariance, x, s, Fin.sum_univ_succ]

-- Overlapping samples with one common unit out of two have zero covariance here.
example : uniform.expect (fun π ↦ centeredTotal s x π * centeredTotal {1, 2} x π) = 0 := by
  rw [covariance_totals _ _ _ _ (by decide), show (s ∩ {1, 2}).card = 1 by decide]
  norm_num [s]

-- All six equiprobable assignments, represented by the two treated labels.
private noncomputable def errors : List ℝ := [-1, -1 / 2, 0, 0, 1 / 2, 1]

example : ([({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}].map
    (fun t ↦ error t x 0 1)) = errors := by
  norm_num [error, x, errors, Fin.sum_univ_succ]

example : (errors.map (fun z ↦ z ^ 2)).sum / 6 = 5 / 12 := by
  norm_num [errors]
