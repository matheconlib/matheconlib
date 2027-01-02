/-
Copyright (c) 2026 Victor H. Aguiar, Tetsuya Kaji, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Tetsuya Kaji, Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.DiDUnified
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Pooled controls, anticipation boundaries and adjustment for different stratum shares -/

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

private lemma regression_zero : comparison.regression (fun _ ↦ ()) () = 0 := by
  have hu : comparison.untreated = 0 := by
    funext i
    simp [Comparison.untreated, panel, potential]
  have h := comparison.transport _ valid
  rw [hu] at h
  simpa [FinDist.expect_eq_sum, marginal_one] using h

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
    cases s
    simp [study, regression_zero]
  have hb : ∀ᵐ z ∂draws.law.toMeasure,
      Weighted.score study.weights (draws.contribution 1 2) z ∈ Set.Icc 3 3 :=
    Filter.Eventually.of_forall fun z ↦ by simp [wrong_score]
  have h := draws.coverage_of_error_bounds 1 2 hN 3 3 (fun _ ↦ valid)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one) hρ hr hb
    (α := 1 / 20) (by norm_num) (by norm_num)
  have ht : study.target = 2 := by simp [Study.target, study, att_two, FinDist.expect_const]
  simpa [ht, radius, FinDist.expect_const] using h

-- A fitted mean of −1 makes the score 1, one below the ATT of 2. The error
-- interval [1/2, 3/2] times imbalance −1 gives a strictly upward correction.
open MeasureTheory in
example {N : ℕ} (hN : 0 < N) :
    1 - 1 / 20 ≤ (Measure.pi (fun _ : Fin N ↦ draws.law.toMeasure)).real
      {z | (2 : ℝ) ∈ Set.Icc
        (Weighted.average study.weights (draws.contribution (-1) 2) N z + 1 / 2)
        (Weighted.average study.weights (draws.contribution (-1) 2) N z + 3 / 2)} := by
  have hr (k : Unit) (_ : 0 < study.weights k) :
      (study.cell k).regression (study.cov k) - (-1 : Unit → Unit → ℝ) k ∈
        Set.Icc (fun _ ↦ 1 / 2) (fun _ ↦ 3 / 2) := by
    constructor <;> intro s <;> cases s <;> norm_num [study, regression_zero]
  have hb : ∀ᵐ z ∂draws.law.toMeasure,
      Weighted.score study.weights (draws.contribution (-1) 2) z ∈ Set.Icc 1 1 := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    fin_cases z <;> norm_num [Weighted.score, study, FinDist.expect_pure,
      Study.Draw.contribution, draws, comparison, Comparison.change, panel, cohort, potential]
  have h := draws.coverage_of_regression_bounds (-1) 2 hN 1 1 (fun _ _ ↦ valid)
    (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 3 / 2) hr hb (α := 1 / 20) (by norm_num) (by norm_num)
  norm_num [Study.target, study, FinDist.expect_pure, att_two, radius, marginal_one,
    min_def, max_def, sub_neg_eq_add] at h ⊢
  exact h

/-! ### A two-stratum panel where raw DiD misses the effect

Units 0 to 3 adopt at date 1, and units 4 to 7 never adopt. Untreated outcomes grow by 4
in stratum 1 and stay flat in stratum 0. Three adopters are in stratum 0, and three controls
are in stratum 1. Each adopter gains 2. The mean untreated change is 1 for adopters and 3
for controls, so both groups' observed means rise by 3. Adjusting for the stratum recovers 2.
-/

namespace TwoStrata

private def cohort (i : Fin 8) : Option ℤ := if i < 4 then some 1 else none

private def stratum (i : Fin 8) : Fin 2 := if i = 3 ∨ 5 ≤ i then 1 else 0

private def potential (h : Option ℤ) (t : ℤ) (i : Fin 8) : ℝ :=
  (if 1 ≤ t then 4 * ((stratum i : ℕ) : ℝ) else 0) + if h = some 1 ∧ 1 ≤ t then 2 else 0

private noncomputable def panel : Panel (Fin 8) where
  law := FinDist.uniform
  cohort := cohort
  observed t i := potential (cohort i) t i
  potential := potential

/-- Adopters at date 1 against never adopters, from date 0 to date 1. -/
private noncomputable def comparison : Comparison panel :=
  Comparison.single ⟨1, none, 0, 1, 0, by decide, le_rfl, by simp⟩
    (by norm_num [panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ])
    (by norm_num [panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ])

private theorem condMean_eq_const {Ω X : Type*} [Fintype Ω] [Fintype X] (d : FinDist Ω)
    (x : Ω → X) (f : Ω → ℝ) (s : X) (c : ℝ) (h : 0 < marginal d x s)
    (hf : ∀ i, x i = s → f i = c) : condMean d x f s = c := by
  classical
  rw [marginal_apply] at h
  rw [condMean, dite_eq_left h]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ hf

private theorem controls_pos (s : Fin 2) : 0 < marginal comparison.controls stratum s := by
  classical
  rw [marginal_apply, Comparison.controls, FinDist.probEvent_eq_sum_ite]
  fin_cases s <;>
    norm_num [comparison, Comparison.single, panel, cohort, stratum, Fin.sum_univ_succ,
      FinDist.pmf_eq_coe, FinDist.conditionalOn_apply, FinDist.condProb_eq_ite,
      FinDist.probEvent_eq_sum_ite, FinDist.uniform_apply]

/-- Within each stratum the untreated trends coincide, and both strata contain controls. -/
theorem comparison_valid : comparison.Valid stratum where
  consistent _ _ _ := rfl
  anticipation s k i hi hs := by
    change s + 0 < k at hs
    have hk : k = 1 := by
      change cohort i = some k at hi
      unfold cohort at hi
      split_ifs at hi
      simpa using hi.symm
    subst hk
    simp [panel, potential, show ¬ 1 ≤ s by omega]
  overlap s _ := controls_pos s
  parallel s hs := by
    rw [condMean_eq_const _ _ _ s (4 * (s : ℕ)) hs,
      condMean_eq_const _ _ _ s (4 * (s : ℕ)) (controls_pos s)] <;>
    · rintro i rfl
      simp [Comparison.untreated, comparison, Comparison.single, panel, potential]

theorem att_eq_two : comparison.att = 2 := by
  change mean panel (some 1) comparison.hg _ = _
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro i _
  simp [comparison, Comparison.single, panel, potential]

/-- Zero regression and a unit ratio give raw DiD, which is zero here. -/
theorem raw_eq_zero : comparison.adjusted stratum 0 1 = 0 := by
  classical
  norm_num [Comparison.adjusted, Comparison.target, Comparison.controls,
    FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_ite, Finset.sum_filter,
    comparison, Comparison.single, Comparison.change, panel, cohort, potential, stratum,
    Fin.sum_univ_succ, FinDist.uniform_apply]

/-- Adjusting for the stratum recovers the effect, by weighting or by regression. -/
theorem adjusted_eq_two :
    comparison.adjusted stratum 0
        (ratio (marginal comparison.target stratum) (marginal comparison.controls stratum)) = 2 ∧
      ∀ ρ, comparison.adjusted stratum (comparison.regression stratum) ρ = 2 := by
  refine ⟨?_, fun ρ ↦ ?_⟩
  · rw [comparison.ipw_eq_att _ comparison_valid, att_eq_two]
  · rw [comparison.dr_eq_att _ comparison_valid _ _ (.inl rfl), att_eq_two]

-- A constant weight of 3 balances only stratum 0. A constant regression of 4
-- is correct only in stratum 1. Neither nuisance works globally.
private theorem weight_three :
    marginal comparison.controls stratum 0 * 3 = marginal comparison.target stratum 0 ∧
    marginal comparison.controls stratum 1 * 3 ≠ marginal comparison.target stratum 1 := by
  classical
  norm_num [marginal_apply, Comparison.controls, Comparison.target, comparison, Comparison.single,
    panel, cohort, stratum, Fin.sum_univ_succ, FinDist.pmf_eq_coe, FinDist.conditionalOn_apply,
    FinDist.condProb_eq_ite, FinDist.probEvent_eq_sum_ite, FinDist.uniform_apply]

private theorem regression_eq (s : Fin 2) : comparison.regression stratum s = 4 * (s : ℕ) := by
  classical
  apply mul_left_cancel₀ (controls_pos s).ne'
  rw [Comparison.regression, marginal_mul_condMean, Finset.sum_filter]
  fin_cases s <;>
    norm_num [marginal_apply, Comparison.controls, Comparison.change, comparison, Comparison.single,
      panel, cohort, potential, stratum, Fin.sum_univ_succ, FinDist.pmf_eq_coe,
      FinDist.conditionalOn_apply, FinDist.condProb_eq_ite, FinDist.probEvent_eq_sum_ite,
      FinDist.uniform_apply]

private theorem mixed (s : Fin 2) :
    marginal comparison.controls stratum s * 3 = marginal comparison.target stratum s ∨
      4 = comparison.regression stratum s := by
  fin_cases s
  · exact .inl weight_three.1
  · right
    norm_num [regression_eq]

example : comparison.adjusted stratum (fun _ ↦ 4) (fun _ ↦ 3) = 2 ∧
    comparison.regression stratum 0 ≠ 4 ∧
    marginal comparison.controls stratum 1 * 3 ≠ marginal comparison.target stratum 1 := by
  refine ⟨?_, by norm_num [regression_eq], weight_three.2⟩
  rw [comparison.dr_eq_att_of_stratum _ comparison_valid _ _ mixed, att_eq_two]

-- The second cell separates adopters from controls and receives no study weight.
private noncomputable def twoCells : Study panel Bool (Fin 2) where
  cell _ := comparison
  cov k i := if k then (if i < 4 then 0 else 1) else stratum i
  weights := FinDist.pure false

example : twoCells.contrast (fun _ _ ↦ 4) (fun _ _ ↦ 3) = twoCells.target := by
  apply twoCells.identified_of_support
  · intro k hk
    cases k
    · exact comparison_valid
    · simp [twoCells] at hk
  · intro k hk
    cases k
    · exact mixed
    · simp [twoCells] at hk

-- At stratum 0 of the omitted cell, both overlap and the nuisance condition fail.
example : twoCells.weights true = 0 ∧ ¬ comparison.Valid (twoCells.cov true) ∧
    ¬ (marginal comparison.controls (twoCells.cov true) 0 * 3 =
        marginal comparison.target (twoCells.cov true) 0 ∨
      4 = comparison.regression (twoCells.cov true) 0) := by
  classical
  have hm : marginal comparison.target (twoCells.cov true) 0 = 1 ∧
      marginal comparison.controls (twoCells.cov true) 0 = 0 := by
    norm_num [marginal_apply, Comparison.controls, Comparison.target, comparison, Comparison.single,
      panel, cohort, twoCells, Fin.sum_univ_succ, FinDist.pmf_eq_coe, FinDist.conditionalOn_apply,
      FinDist.condProb_eq_ite, FinDist.probEvent_eq_sum_ite, FinDist.uniform_apply]
  obtain ⟨hp, hq⟩ := hm
  refine ⟨by simp [twoCells], ?_, ?_⟩
  · intro h
    have := h.overlap 0 (by rw [hp]; exact zero_lt_one)
    simp [hq] at this
  · rw [hp, hq]
    rw [marginal_apply] at hq
    norm_num [Comparison.regression, condMean, hq]

-- Even with that invalid second cell, the centered interval covers the study target.
open MeasureTheory in
open scoped NNReal in
example {Ξ : Type*} [Fintype Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    (P : twoCells.Draw Ξ) {N : ℕ} (hN : 0 < N) (L U : ℝ)
    (hb : ∀ᵐ z ∂P.law.toMeasure, Weighted.score twoCells.weights
      (P.contribution (fun _ _ ↦ 4) (fun _ _ ↦ 3)) z ∈ Set.Icc L U)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    let R := radius ((‖U - L‖₊ / 2) ^ 2 / N) α
    let A := Weighted.average twoCells.weights (P.contribution (fun _ _ ↦ 4) (fun _ _ ↦ 3)) N
    1 - α ≤ (Measure.pi (fun _ : Fin N ↦ P.law.toMeasure)).real
      {z | twoCells.target ∈ Set.Icc (A z - R) (A z + R)} := by
  refine P.coverage_of_support (fun _ _ ↦ 4) (fun _ _ ↦ 3) hN L U ?_ ?_ hb hα hα'
  · rintro (_ | _) hk
    · exact comparison_valid
    · simp [twoCells] at hk
  · rintro (_ | _) hk
    · exact mixed
    · simp [twoCells] at hk

end TwoStrata

-- With disjoint supports the algebra still works when the regression extrapolates correctly.
-- The comparison identification theorem separately requires overlap.
example : ¬ Overlap (FinDist.pure false) (FinDist.pure true) ∧
    remainder (FinDist.pure false) (FinDist.pure true) 0 (fun s ↦ if s then 1 else 0) 0 = 0 := by
  constructor
  · intro h
    have := h false (by simp)
    simp at this
  · apply remainder_zero_of_stratum
    intro s
    cases s <;> simp

-- Any fitted value outside control support leaves the ATT intact under overlap.
example {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] {D : Panel Ω}
    (C : Comparison D) (x : Ω → X) (h : C.Valid x) (ρ : X → ℝ) (s : X)
    (hs : marginal C.controls x s = 0) (v : ℝ) :
    C.adjusted x (Function.update (C.regression x) s v) ρ = C.att := by
  apply C.dr_eq_att_of_regression_on_support x h
  intro t ht
  exact Function.update_of_ne (show t ≠ s by rintro rfl; exact ht.ne' hs) _ _

end MathEconLibTest.Econometrics.DiDComparison
