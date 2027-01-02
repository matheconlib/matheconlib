/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePredictionBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A fine-grid optimum that worsens the compressed loss

The donors have quantiles (−1, 1) and (2, 2) at two equally weighted ranks. The target
is zero. At weight p on the second donor the fine-grid loss is (1 − p)² + 4p², minimized
at 1/5. Pooling the ranks gives loss 4p², minimized at zero. The second donor alone pays
one later, so its weight is the post-treatment prediction.
-/

set_option linter.privateModule false

open MathEconLib.Probability
open MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

namespace MathEconLibTest.Econometrics.SyntheticDiDQuantilePredictionBounds

noncomputable section

private def π : FinDist Unit := FinDist.pure ()
private def ranks (_ : Unit) : FinDist (Fin 2) := FinDist.uniform
private def x (i : Bool) (k : Fin 2) : ℝ := if i then 2 else ![-1, 1] k
private def y (_ : Fin 2) : ℝ := 0
private def z (i : Bool) : ℝ := if i then 1 else 0

private def blend (t : unitInterval) : FinDist Bool :=
  FinDist.mixture t (FinDist.pure true) (FinDist.pure false)

private def fit : FinDist Bool := blend ⟨1 / 5, by norm_num, by norm_num⟩
private def report : FinDist Bool := FinDist.pure false
private def anchor : FinDist Bool := blend ⟨1 / 2, by norm_num, by norm_num⟩

example (i : Bool) : Monotone (x i) := by
  intro j k hjk
  cases i <;> fin_cases j <;> fin_cases k <;> norm_num [x] at *

private theorem binX (i : Bool) (b : Unit) : compressedX ranks x i b = if i then 2 else 0 := by
  cases i <;> norm_num [compressedX, ranks, x, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    Fin.sum_univ_two, smul_eq_mul]

private theorem binY (b : Unit) : compressedY ranks y b = 0 :=
  (ranks b).expect_const 0

private theorem fine_law : FinDist.finMixture π ranks = FinDist.uniform :=
  FinDist.finMixture_pure_left () ranks

private theorem fit_optimal : IsFit (FinDist.finMixture π ranks) x y fit := by
  have hg : gradient (FinDist.finMixture π ranks) x y fit = fun _ ↦ 8 / 5 := by
    funext i
    rw [fine_law]
    cases i <;> norm_num [gradient, barycenter, x, y, fit, blend,
      FinDist.expect_mixture, FinDist.expect_pure, FinDist.uniform_pmf, Fin.sum_univ_two,
      smul_eq_mul]
  rw [isFit_iff_gradient_le, hg, FinDist.expect_const]
  exact fun _ ↦ le_rfl

-- The compressed optimum excludes the full-grid solution if its compressed loss is the cutoff.
example : IsFit (FinDist.finMixture π ranks) x y fit ∧ fit.expect z = 1 / 5 ∧
    IsFit π (compressedX ranks x) (compressedY ranks y) report ∧
    loss π (compressedX ranks x) (compressedY ranks y) report <
      loss π (compressedX ranks x) (compressedY ranks y) fit := by
  refine ⟨fit_optimal, ?_, ?_, ?_⟩
  · norm_num [fit, blend, z, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  · intro v
    simp [loss, π, binX, binY, report, FinDist.expect_pure, sq_nonneg]
  · norm_num [loss, π, binX, binY, report, fit, blend, FinDist.expect_mixture,
      FinDist.expect_pure, smul_eq_mul]

-- A positive multiplier at the half-and-half anchor cuts the naive upper bound from 1 to 1/2.
example (v : FinDist Bool) (hv : IsFit (FinDist.finMixture π ranks) x y v) :
    v.expect z ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hg : gradient π (compressedX ranks x) (compressedY ranks y) anchor =
      fun i ↦ if i then 4 else 0 := by
    funext i
    cases i <;> norm_num [gradient, barycenter, π, binX, binY, anchor, blend,
      FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  have h := prediction_mem_Icc_of_compressed π ranks x y report v (hv report) z report anchor
    (l := 0) (u := 0) (μ := 0) (ν := 1 / 4) le_rfl (by norm_num)
    (by intro i; cases i <;> norm_num [z])
    (by rw [hg]; intro i; cases i <;> norm_num [z])
  dsimp only at h
  rw [hg] at h
  have hreport : loss (FinDist.finMixture π ranks) x y report = 1 := by
    rw [fine_law]
    norm_num [loss, x, y, report, FinDist.expect_pure, FinDist.uniform_pmf,
      Fin.sum_univ_two]
  rw [hreport] at h
  norm_num [loss, binX, binY, π, anchor, blend, FinDist.expect_mixture,
    FinDist.expect_pure, smul_eq_mul] at h
  exact h

end

end MathEconLibTest.Econometrics.SyntheticDiDQuantilePredictionBounds
