/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DiDEventInference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two adoption cohorts, one shared control draw

The two adopters each gain one. The two never-treated units have slopes −1
and +1. A block draws one of them uniformly and uses it at both adoption dates.
The two comparison errors coincide. Their weighted average is still ±1, so
the independent sample size is the number of blocks. All data are constructed.
-/

set_option linter.privateModule false

open MeasureTheory MathEconLib.Probability MathEconLib.Examples.Econometrics.StaggeredDiD
open scoped NNReal

namespace MathEconLibTest.Econometrics.SharedControl

private def cohort (i : Fin 4) : Option ℤ :=
  if i = 0 then some 1 else if i = 1 then some 2 else none

private def potential (c : Option ℤ) (t : ℤ) (i : Fin 4) : ℝ :=
  (if i = 2 then -(t : ℝ) else if i = 3 then (t : ℝ) else 0) +
    if c = some 1 ∧ 1 ≤ t ∨ c = some 2 ∧ 2 ≤ t then 1 else 0

private noncomputable def panel : Panel (Fin 4) where
  law := FinDist.uniform
  cohort := cohort
  observed t i := potential (cohort i) t i
  potential := potential

private abbrev G : Finset ℤ := {1, 2}

private lemma dates (g : G) : g.val = 1 ∨ g.val = 2 := by
  simpa only [G, Finset.mem_insert, Finset.mem_singleton] using g.property

private noncomputable def study : EventStudy panel G 0 where
  baseline g := g.val - 1
  control _ := none
  a := 0
  before _ := by omega
  safe _ _ := by simp
  target_pos g := by
    rcases dates g with h | h <;>
      norm_num [h, panel, cohort, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_succ]
  control_pos _ := by
    classical
    rw [FinDist.probEvent_eq_sum_ite]
    norm_num [panel, cohort, Fin.sum_univ_succ]

private noncomputable def B : FinDist (Fin 2) := FinDist.uniform
private def T (g : G) (_ : Fin 2) : Fin 4 := if g.val = 1 then 0 else 1
private def C (_ : G) (z : Fin 2) : Fin 4 := if z = 0 then 2 else 3

private lemma score (w : FinDist G) (z : Fin 2) :
    study.blockScore w T C z = if z = 0 then 2 else 0 := by
  unfold EventStudy.blockScore Weighted.score EventStudy.gap
  refine Eq.trans ?_ (w.expect_const _)
  apply congrArg w.expect
  funext g
  rcases dates g with h | h <;> fin_cases z <;>
    norm_num [study, T, C, h, panel, cohort, potential]

-- Coverage at the adoption date for any fixed convex combination of the two effects.
example (w : FinDist G) {N : ℕ} (hN : 0 < N) :
    1 - 1 / 20 ≤ (Measure.pi (fun _ : Fin N ↦ B.toMeasure)).real
      {z | (1 : ℝ) ∈ Set.Icc
        (study.blockAverage w T C N z - radius (1 / N) (1 / 20))
        (study.blockAverage w T C N z + radius (1 / N) (1 / 20))} := by
  have ht (g : G) (f : Fin 4 → ℝ) :
      B.expect (fun z ↦ f (T g z)) = mean panel (some g.val) (study.target_pos g) f := by
    rw [show (fun z ↦ f (T g z)) = fun _ : Fin 2 ↦ f (T g 0) from rfl, FinDist.expect_const]
    symm
    apply FinDist.expect_conditionalOn_of_forall_mem
    intro i hi
    rcases dates g with h | h <;> fin_cases i <;> simp_all [panel, T, cohort]
  have hc (g : G) (f : Fin 4 → ℝ) :
      B.expect (fun z ↦ f (C g z)) = mean panel (study.control g) (study.control_pos g) f := by
    classical
    rw [mean, FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_ite, Finset.sum_filter]
    norm_num [B, C, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, study, panel, cohort,
      Fin.sum_univ_succ, FinDist.uniform_apply]
    ring
  have ha : ∀ s k i, panel.cohort i = some k → s + study.a < k →
      panel.potential (some k) s i = panel.potential none s i := by
    intro s k i _ hs
    change s + 0 < k at hs
    simp [panel, potential, show ¬(k = 1 ∧ 1 ≤ s ∨ k = 2 ∧ 2 ≤ s) by omega]
  have hp (g : G) :
      mean panel (some g.val) (study.target_pos g)
        (panel.potential none (g.val + (0 : ℕ)) - panel.potential none (study.baseline g)) =
      mean panel (study.control g) (study.control_pos g)
        (panel.potential none (g.val + (0 : ℕ)) - panel.potential none (study.baseline g)) := by
    rw [← ht, ← hc]
    rcases dates g with h | h <;>
      norm_num [B, T, C, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, study, h, panel,
        potential, Fin.sum_univ_succ, FinDist.uniform_apply]
  have hb : ∀ᵐ z ∂B.toMeasure, study.blockScore w T C z ∈ Set.Icc 0 2 := by
    exact Filter.Eventually.of_forall fun z ↦ by rw [score]; split <;> norm_num
  have cov := study.blockAverage_att_coverage w B T C hN 0 2 ht hc
    (fun _ _ ↦ rfl) ha hp hb (α := 1 / 20) (by norm_num) (by norm_num)
  rw [← study.weightedContrast_eq w (fun _ _ ↦ rfl) ha hp,
    ← study.blockScore_expect w B T C ht hc] at cov
  have hmean : B.expect (study.blockScore w T C) = 1 := by
    norm_num [B, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, Fin.sum_univ_succ,
      FinDist.uniform_apply, score]
  rw [hmean] at cov
  simpa [Real.norm_eq_abs] using cov

end MathEconLibTest.Econometrics.SharedControl
