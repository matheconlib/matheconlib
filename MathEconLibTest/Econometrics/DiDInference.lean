/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.DiDInference

/-! # Finite-sample DiD inference interface and radius checks -/

set_option linter.privateModule false

open MeasureTheory MathEconLib.Examples.Econometrics.StaggeredDiD

section Identification

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {D : Panel Ω} {w : Window} (P : SamplePlan D w)
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (anticipation : ∀ s k i, D.cohort i = some k → s + w.a < k →
      D.potential (some k) s i = D.potential none s i)
    (parallel : mean D (some w.g) P.hg (D.potential none w.t - D.potential none w.b) =
      mean D w.control P.hc (D.potential none w.t - D.potential none w.b))

include consistent anticipation parallel

example :
    (∫ z, P.estimate z ∂P.samplingLaw) = effect D (some w.g) P.hg w.t :=
  P.unbiased consistent anticipation parallel

example {L U α : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U)
    (hα : 0 < α) (hα' : α < 1) :
    1 - α ≤ P.samplingLaw.real {z | effect D (some w.g) P.hg w.t ∈
      Set.Icc (P.estimate z - radius (P.proxy L U) α)
        (P.estimate z + radius (P.proxy L U) α)} :=
  P.att_coverage consistent anticipation parallel hb hα hα'

example {L U α θ : ℝ}
    (hb : ∀ i, D.cohort i = some w.g ∨ D.cohort i = w.control →
      (D.observed w.t - D.observed w.b) i ∈ Set.Icc L U)
    (hα : 0 < α) (hα' : α < 1) (null : effect D (some w.g) P.hg w.t = θ) :
    P.samplingLaw.real {z | radius (P.proxy L U) α < |P.estimate z - θ|} ≤ α :=
  P.rejection_le consistent anticipation parallel hb hα hα' null

end Identification

-- A symbolic radius calculation for the declared sizes and range, without sample data.
example {Ω : Type*} [Fintype Ω] {D : Panel Ω} {w : Window}
    (P : SamplePlan D w) (hm : P.m = 1000) (hn : P.n = 4000) :
    radius (P.proxy (-1) 1) (1 / 20) = Real.sqrt (Real.log 40 / 400) := by
  unfold radius SamplePlan.proxy
  congr 1
  norm_num [hm, hn, Real.norm_eq_abs]
  ring
