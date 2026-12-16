/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DiDUnified
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Constructed pooled-control identification and anticipation boundary test -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.StaggeredDiD
open Strata Adjustment

namespace MathEconLibTest.Econometrics.DiDComparison

private def cohort (i : Fin 4) : Option ℤ :=
  if i = 0 then some 2 else if i = 1 then some 4 else if i = 2 then none else some 3

private def potential (c : Option ℤ) (t : ℤ) (_i : Fin 4) : ℝ :=
  match c with
  | none => 0
  | some k => if k ≤ t then 2 else 0

private noncomputable def panel : Panel (Fin 4) where
  law := FinDist.uniform
  cohort := cohort
  observed t i := potential (cohort i) t i
  potential := potential

private noncomputable def comparison : Comparison panel where
  g := 2
  b := 0
  t := 2
  a := 1
  pool := Comparison.notYet 2 1
  before := by decide
  after := by decide
  safe k h := (Comparison.notYet_safe 2 1 k).mp h
  hg := by norm_num [panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]
  hc := by norm_num [panel, cohort, Comparison.notYet,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

-- The actual pool contains both later and never-treated units, excluding the boundary.
example : comparison.pool (panel.cohort 1) = true ∧
    comparison.pool (panel.cohort 2) = true ∧
    comparison.pool (panel.cohort 3) = false := by decide

private theorem marginal_one (d : FinDist (Fin 4)) :
    marginal d (fun _ ↦ ()) () = 1 := by
  rw [marginal_apply]
  simp [FinDist.probEvent_eq_sum_filter]

private theorem valid : comparison.Valid (fun _ ↦ ()) where
  consistent _ _ _ := rfl
  anticipation s k i _ hs := by
    have hk : ¬ k ≤ s := by change s + (1 : ℤ) < k at hs; omega
    simp [panel, potential, hk]
  overlap s _ := by
    cases s
    rw [marginal_one]
    norm_num
  parallel s _ := by
    have hu : comparison.untreated = 0 := by
      funext i
      simp [Comparison.untreated, panel, potential]
    rw [hu]
    simp [condMean, FinDist.expect]

private theorem att_two : comparison.att = 2 := by
  change mean panel (some 2) comparison.hg (panel.potential (some 2) 2 -
    panel.potential none 2) = 2
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro i _
  norm_num [panel, potential]

-- Apply identification with the actual pooled law.
example : comparison.adjusted (fun _ ↦ ()) 0
    (ratio (marginal comparison.target (fun _ ↦ ()))
      (marginal comparison.controls (fun _ ↦ ()))) = 2 := by
  rw [comparison.ipw_eq_att _ valid, att_two]

-- The same design has a single cell. The paired observation uses the target
-- and one uniformly sampled member of the two-unit control pool.
private noncomputable def study : Study panel Unit Unit where
  cell _ := comparison
  cov _ _ := ()
  weights := FinDist.pure ()

private noncomputable def draws : study.Draw (Fin 2) where
  law := FinDist.uniform
  T _ _ := 0
  C _ z := if z = 0 then 1 else 2
  treated k f := by
    rw [FinDist.expect_const]
    symm
    apply FinDist.expect_conditionalOn_of_forall_mem
    intro i hi
    fin_cases i <;> simp_all [study, comparison, panel, cohort]
  control k f := by
    rw [Comparison.controls, FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_ite,
      Finset.sum_filter]
    norm_num [FinDist.expect_eq_sum, FinDist.pmf_eq_coe, study, comparison, panel,
      cohort, Comparison.notYet, Fin.sum_univ_succ, FinDist.uniform_apply]
    ring

-- Set the regression to 1 instead of 0 and the ratio to 2 instead of 1.
-- Every draw now gives 3, exactly one above the true effect. The error
-- allowance 1 × 1 restores coverage even with zero sampling radius.
private lemma wrong_score (z : Fin 2) :
    Weighted.score study.weights (draws.contribution 1 2) z = 3 := by
  fin_cases z <;> norm_num [Weighted.score, study, FinDist.expect_pure,
    Study.Draw.contribution, draws, comparison, Comparison.change, panel, cohort, potential]

open MeasureTheory in
example {N : ℕ} (hN : 0 < N) :
    1 - 1 / 20 ≤ (Measure.pi (fun _ : Fin N ↦ draws.law.toMeasure)).real
      {z | (2 : ℝ) ∈ Set.Icc (Weighted.average study.weights (draws.contribution 1 2) N z - 1)
        (Weighted.average study.weights (draws.contribution 1 2) N z + 1)} := by
  have hρ (k s : Unit) :
      |ratio (marginal (study.cell k).target (study.cov k))
        (marginal (study.cell k).controls (study.cov k)) s - (2 : ℝ)| ≤ 1 := by
    cases s
    norm_num [ratio, study]
  have hr (k s : Unit) : |(study.cell k).regression (study.cov k) s - 1| ≤ 1 := by
    have hu : comparison.untreated = 0 := by
      funext i
      simp [Comparison.untreated, panel, potential]
    have h := comparison.transport _ valid
    rw [hu] at h
    have hreg : comparison.regression (fun _ ↦ ()) () = 0 := by
      simpa [FinDist.expect_eq_sum, marginal_one] using h
    cases s
    simp [study, hreg]
  have hb : ∀ᵐ z ∂draws.law.toMeasure,
      Weighted.score study.weights (draws.contribution 1 2) z ∈ Set.Icc 3 3 :=
    Filter.Eventually.of_forall fun z ↦ by simp [wrong_score]
  have h := draws.coverage_of_error_bounds 1 2 hN 3 3 (fun _ ↦ valid)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) hρ hr hb
    (α := 1 / 20) (by norm_num) (by norm_num)
  have ht : study.target = 2 := by simp [Study.target, study, att_two, FinDist.expect_const]
  simpa [ht, radius, FinDist.expect_const] using h

end MathEconLibTest.Econometrics.DiDComparison
