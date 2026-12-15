/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib.ScoringRule
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-trade Brier market

A trader with a 70% belief replaces the 40% incumbent report. The payment is
0.54 on outcome 1 and -0.66 on outcome 0, with expected payment 0.18 at that belief.
A second trade changes the report to 60% and pays -0.14 on outcome 1 and 0.26 on outcome 0.
The two trades settle for the same total payment as a direct change from 40% to 60%.
Uniform initialization gives a sharp net subsidy bound of 0.5 score units.
-/

set_option linter.privateModule false

noncomputable section

open MathEconLib MathEconLib.Probability MathEconLib.ScoringRule MeasureTheory

namespace MathEconLibExamples.ScoringRule.Market

local instance : MeasurableSpace (Fin 2) := ⊤

private abbrev Report := (Set.univ : Set (ProbabilityMeasure (Fin 2)))

private def binaryWeights (p : unitInterval) : FinDist (Fin 2) :=
  FinDist.mixture p (FinDist.pure 1) (FinDist.pure 0)

private def report (p : unitInterval) : Report :=
  ⟨ProbabilityMeasure.equivStdSimplex.symm (binaryWeights p), Set.mem_univ _⟩

private theorem report_weight_zero (p : unitInterval) :
    (ProbabilityMeasure.equivStdSimplex (report p).val) 0 = 1 - (p : ℝ) := by
  change FinDist.pmf (ProbabilityMeasure.equivStdSimplex
    (ProbabilityMeasure.equivStdSimplex.symm (binaryWeights p))) 0 = _
  rw [Equiv.apply_symm_apply]
  norm_num [binaryWeights, FinDist.mixture_pmf, FinDist.pure_pmf, -FinDist.pmf_eq_coe]

private theorem report_weight_one (p : unitInterval) :
    (ProbabilityMeasure.equivStdSimplex (report p).val) 1 = (p : ℝ) := by
  change FinDist.pmf (ProbabilityMeasure.equivStdSimplex
    (ProbabilityMeasure.equivStdSimplex.symm (binaryWeights p))) 1 = _
  rw [Equiv.apply_symm_apply]
  norm_num [binaryWeights, FinDist.mixture_pmf, FinDist.pure_pmf, -FinDist.pmf_eq_coe]

private def initial : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
private def belief : unitInterval := ⟨7 / 10, by norm_num, by norm_num⟩
private def subsequent : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩
private def fair : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private def certain : unitInterval := ⟨1, by norm_num, by norm_num⟩

private theorem report_regret (p q : unitInterval) :
    brier.regret (report p) (report q) = 2 * ((p : ℝ) - (q : ℝ)) ^ 2 := by
  simp only [brier_regret, Fin.sum_univ_two, report_weight_zero, report_weight_one]
  ring

example : (brier.marketUpdate (report initial) (report belief) (1 : Fin 2)) = 27 / 50 := by
  norm_num [marketUpdate_apply, brier_apply, Fin.sum_univ_two,
    report_weight_zero, report_weight_one, initial, belief]

example : (brier.marketUpdate (report initial) (report belief) (0 : Fin 2)) = -33 / 50 := by
  norm_num [marketUpdate_apply, brier_apply, Fin.sum_univ_two,
    report_weight_zero, report_weight_one, initial, belief]

example : (brier.marketUpdate (report initial)).truthfulScore (report belief) = 9 / 50 := by
  rw [brier.truthfulScore_marketUpdate brier_isStrictlyProper.toIsProper.integrable, report_regret]
  norm_num [belief, initial]

example : (brier.marketUpdate (report belief) (report subsequent) (1 : Fin 2)) = -7 / 50 := by
  norm_num [marketUpdate_apply, brier_apply, Fin.sum_univ_two,
    report_weight_zero, report_weight_one, belief, subsequent]

example : (brier.marketUpdate (report belief) (report subsequent) (0 : Fin 2)) = 13 / 50 := by
  norm_num [marketUpdate_apply, brier_apply, Fin.sum_univ_two,
    report_weight_zero, report_weight_one, belief, subsequent]

private def reports : Fin 3 → Report := ![report initial, report belief, report subsequent]

example (y : Fin 2) :
    (∑ i : Fin 2, brier.marketUpdate (reports i.castSucc) (reports i.succ) y) =
      if y = 1 then 2 / 5 else -2 / 5 := by
  rw [brier.sum_marketUpdate]
  fin_cases y <;>
    norm_num [reports, Fin.last, brier_apply, Fin.sum_univ_two, report_weight_zero,
      report_weight_one, initial, subsequent]

private theorem brier_le_one (Q : Report) (y : Fin 2) : brier Q y ≤ 1 := by
  let p := ProbabilityMeasure.equivStdSimplex Q.val
  rw [brier_apply, Fin.sum_univ_two]
  fin_cases y
  · change 2 * p 0 - (p 0 ^ 2 + p 1 ^ 2) ≤ 1
    calc
      _ = 1 - ((p 0 - 1) ^ 2 + p 1 ^ 2) := by ring
      _ ≤ 1 := sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · change 2 * p 1 - (p 0 ^ 2 + p 1 ^ 2) ≤ 1
    calc
      _ = 1 - (p 0 ^ 2 + (p 1 - 1) ^ 2) := by ring
      _ ≤ 1 := sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem fair_brier (y : Fin 2) : brier (report fair) y = 1 / 2 := by
  fin_cases y <;>
    norm_num [brier_apply, Fin.sum_univ_two, report_weight_zero, report_weight_one, fair]

example {n : ℕ} (q : Fin (n + 1) → Report) (h0 : q 0 = report fair) (y : Fin 2) :
    (∑ i : Fin n, brier.marketUpdate (q i.castSucc) (q i.succ) y) ≤ 1 / 2 := by
  have h := brier.sum_marketUpdate_le q y (fun Q ↦ brier_le_one Q y)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rwa [h0, fair_brier, hhalf] at h

example : (brier.marketUpdate (report fair) (report certain) (1 : Fin 2)) = 1 / 2 := by
  norm_num [marketUpdate_apply, brier_apply, Fin.sum_univ_two,
    report_weight_zero, report_weight_one, fair, certain]

end MathEconLibExamples.ScoringRule.Market
