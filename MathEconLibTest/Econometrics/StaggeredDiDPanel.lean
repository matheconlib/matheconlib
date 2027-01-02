/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.StaggeredDiD
import MathEconLibExamples.Econometrics.DiDEventStudy
import MathEconLibExamples.Econometrics.DiDPropensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Constructed staggered DiD panel

The three equally likely types adopt at date 1, date 2, or never. Untreated
outcomes are zero. The early effect is 2 at date 1 and 8 at date 2. The late
effect is 4 at date 2. Thus the late-versus-never change gap is 4, while using
the already-treated early cohort gives -2. These are constructed, not empirical,
numbers. The checks use the panel's actual conditional cohort means.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.StaggeredDiD

namespace MathEconLibTest.Econometrics.StaggeredDiDPanel

private def cohort (i : Fin 3) : Option ℤ :=
  if i = 0 then some 1 else if i = 1 then some 2 else none

private def potential (c : Option ℤ) (t : ℤ) (_i : Fin 3) : ℝ :=
  if c = some 1 then (if t < 1 then 0 else if t = 1 then 2 else 8)
  else if c = some 2 then (if t < 2 then 0 else 4) else 0

private noncomputable def panel : Panel (Fin 3) where
  law := FinDist.uniform
  cohort := cohort
  observed t i := potential (cohort i) t i
  potential := potential

private theorem mass (i : Fin 3) :
    0 < panel.law.probEvent {j | panel.cohort j = cohort i} := by
  fin_cases i <;>
    norm_num [panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

private theorem mean_type (i : Fin 3) (f : Fin 3 → ℝ) :
    mean panel (cohort i) (mass i) f = f i := by
  apply FinDist.expect_conditionalOn_of_forall_mem
  intro j hj
  have hij : j = i := by
    fin_cases i <;> fin_cases j <;> simp_all [panel, cohort]
  rw [hij]

-- Consistency and a common zero untreated path hold by construction.
example (t : ℤ) (i : Fin 3) :
    panel.observed t i = panel.potential (panel.cohort i) t i := rfl

example (t : ℤ) (i : Fin 3) : panel.potential none t i = 0 := by
  simp [panel, potential]

-- Late versus never recovers the true late effect via `did_eq_att` on window 1 → 2.
example : mean panel (cohort 1) (mass 1) (panel.observed 2 - panel.observed 1) -
    mean panel (cohort 2) (mass 2) (panel.observed 2 - panel.observed 1) = 4 := by
  let w : Window := ⟨2, none, 1, 2, 0, by decide, le_rfl, by simp⟩
  have hdid := did_eq_att panel w (mass 1) (mass 2)
    (fun _ _ _ ↦ rfl)
    (fun s k i hki hlt ↦ by
      fin_cases i
      · have hk : k = 1 := by simpa [panel, cohort] using hki.symm
        subst hk
        have hs : s < 1 := by omega
        simp [panel, potential, hs]
      · have hk : k = 2 := by simpa [panel, cohort] using hki.symm
        subst hk
        have hs : s < 2 := by omega
        simp [panel, potential, hs]
      · simp [panel, cohort] at hki)
    (by
      change mean panel (cohort 1) (mass 1) _ = mean panel (cohort 2) (mass 2) _
      rw [mean_type, mean_type]
      norm_num [panel, potential])
  have hatt : mean panel (some w.g) (mass 1)
      (panel.potential (some w.g) w.t - panel.potential none w.t) = 4 := by
    change mean panel (cohort 1) (mass 1) _ = 4
    rw [mean_type]
    norm_num [panel, cohort, potential, w]
  exact hdid.trans hatt

-- The early cohort's effect grows by 6, giving the contaminated comparison 4 - 6 = -2.
example : mean panel (cohort 1) (mass 1) (panel.observed 2 - panel.observed 1) -
    mean panel (cohort 0) (mass 0) (panel.observed 2 - panel.observed 1) = -2 := by
  rw [mean_type, mean_type]
  norm_num [panel, cohort, potential]

example : effect panel (cohort 1) (mass 1) 2 = 4 := by
  rw [effect, mean_type]
  norm_num [panel, cohort, potential]

example : effect panel (cohort 0) (mass 0) 1 = 2 := by
  rw [effect, mean_type]
  norm_num [panel, cohort, potential]

private noncomputable def study : EventStudy panel {1, 2} 0 where
  baseline g := g.val - 1
  control _ := none
  a := 0
  before _ := by omega
  safe _ _ := by simp
  target_pos g := by
    have hg : g.val = 1 ∨ g.val = 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using g.property
    rcases hg with hg | hg
    · simpa [hg, cohort] using mass 0
    · simpa [hg, cohort] using mass 1
  control_pos _ := by simpa [cohort] using mass 2

-- At lag zero the equal cohort shares average the clean effects 2 and 4 to 3.
example : (study.shares (by simp)).expect study.contrast = 3 := by
  have hu : (Finset.univ : Finset ({1, 2} : Finset ℤ)) =
      {⟨1, by simp⟩, ⟨2, by simp⟩} := by
    ext g
    simpa only [Finset.mem_univ, true_iff, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff] using g.property
  simp only [FinDist.expect_eq_sum, FinDist.pmf_eq_coe, EventStudy.shares_apply, hu]
  norm_num [EventStudy.contrast, study, mean, FinDist.expect_conditionalOn,
    panel, cohort, potential, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ,
    Finset.sum_filter, FinDist.uniform_apply]

/-! ### Target propensity among the eligible cohorts

At date 1 the target is the early cohort. The late and never-treated cohorts form the
control pool. Stratum 0 contains both adopting cohorts and stratum 1 contains the never
treated. Stratum 2 is empty.
-/

open Strata Adjustment

private noncomputable def early : Comparison panel where
  g := 1
  b := 0
  t := 1
  a := 0
  pool := Comparison.notYet 1 0
  before := by decide
  after := le_rfl
  safe k h := (Comparison.notYet_safe 1 0 k).mp h
  hg := mass 0
  hc := by norm_num [panel, cohort, Comparison.notYet,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

private def stratum (i : Fin 3) : Fin 3 := if i = 2 then 1 else 0

example : early.targetShare = 1 / 3 := by
  norm_num [Comparison.targetShare, early, panel, cohort, Comparison.notYet,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

example : propensity (marginal early.target stratum) (marginal early.controls stratum)
    early.targetShare 0 = 1 / 2 := by
  refine (early.propensity_eq_conditionalOn stratum 0 ?_).trans ?_
  · rw [FinDist.probEvent_eq_sum_ite]
    norm_num [early, panel, cohort, stratum, Comparison.notYet, Fin.sum_univ_succ]
  · rw [FinDist.probEvent_conditionalOn, FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite]
    norm_num [early, panel, cohort, stratum, Comparison.notYet, Fin.sum_univ_succ]

example : propensity (marginal early.target stratum) (marginal early.controls stratum)
    early.targetShare 2 = 0 := by
  rw [early.propensity_eq_panelPropensity, Comparison.panelPropensity,
    FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite]
  norm_num [stratum, Fin.sum_univ_succ]

private theorem arm_masses (s : Fin 3) :
    marginal early.target stratum s = (if s = 0 then 1 else 0) ∧
      marginal early.controls stratum s = (if s = 2 then 0 else 1 / 2) := by
  rw [marginal_apply, marginal_apply, Comparison.target, Comparison.controls,
    FinDist.probEvent_conditionalOn, FinDist.probEvent_conditionalOn]
  simp only [FinDist.probEvent_eq_sum_ite]
  fin_cases s <;> norm_num [early, panel, cohort, stratum, Comparison.notYet, Fin.sum_univ_succ]

example : (early.panelPropensity stratum 0 / (1 - early.panelPropensity stratum 0)) /
    (marginal early.controls stratum).expect
      (fun y ↦ early.panelPropensity stratum y / (1 - early.panelPropensity stratum y)) = 2 := by
  rw [early.normalized_panel_odds_eq]
  · rw [ratio, (arm_masses 0).1, (arm_masses 0).2]
    norm_num
  · intro s
    rw [(arm_masses s).1, (arm_masses s).2]
    fin_cases s <;> norm_num

-- At date 2 the early cohort is ineligible. The late-versus-never comparison
-- has prior share 1/2, and stratum 0 now contains only the target. Bayes still applies.
private noncomputable def late : Comparison panel :=
  Comparison.single ⟨2, none, 1, 2, 0, by decide, le_rfl, by simp⟩ (mass 1) (mass 2)

example : late.targetShare = 1 / 2 := by
  norm_num [Comparison.targetShare, late, Comparison.single, panel, cohort,
    FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]

example : propensity (marginal late.target stratum) (marginal late.controls stratum)
    late.targetShare 0 = 1 := by
  refine (late.propensity_eq_conditionalOn stratum 0 ?_).trans ?_
  · rw [FinDist.probEvent_eq_sum_ite]
    norm_num [late, Comparison.single, panel, cohort, stratum, Fin.sum_univ_succ]
  · rw [FinDist.probEvent_conditionalOn, FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite]
    norm_num [late, Comparison.single, panel, cohort, stratum, Fin.sum_univ_succ]

end MathEconLibTest.Econometrics.StaggeredDiDPanel
