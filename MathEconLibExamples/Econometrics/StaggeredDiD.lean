/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
public import MathEconLibExamples.Econometrics.StaggeredDiD.Calendar
import Mathlib.Tactic.Ring

/-!
# One staggered difference-in-differences comparison

Work within one stratum, with one outcome observed at both dates. A cohort is indexed
by its adoption date, with `none` for never treated. A positive anticipation allowance
can make a future-treated control inadmissible even before its adoption date.

## Main statements

* `change_eq` decomposes an observed change within any cohort. Both the clean
  comparison here and the already-treated comparison in `AlreadyTreated` use it.
* `did_eq_att_of_means` identifies the average treatment effect on the treated (ATT)
  from restrictions on cohort means. `twoPeriod_eq_att` gives the classical case.
* `did_eq_att` derives the requisite zero effects from timing and pointwise bounded
  anticipation. `DiDEventStudy` applies it across cohorts at a fixed relative date.

## References

Brantly Callaway and Pedro H. C. Sant'Anna (2021), *Difference-in-Differences with
multiple time periods*, Journal of Econometrics 225(2), 200–230.
[DOI](https://doi.org/10.1016/j.jeconom.2020.12.001), [Theorem 1](https://arxiv.org/pdf/1803.09015).
This finite example uses a single
comparison cohort and parallel untreated mean changes over a chosen interval. We prove
a version with restrictions on three cohort means and a corollary with pointwise
bounded anticipation. The calendar follows [Lean DiD](https://github.com/vaguiarl/lean-did).
We take the complete panel as the population. `DiDInference` samples units from
its cohort laws and derives a finite-sample confidence interval.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω]

variable (D : Panel Ω) (w : Window)

/-- Three zero mean effects suffice under consistency and parallel untreated changes.
They are economic assumptions beyond the calendar restrictions. -/
theorem did_eq_att_of_means
    (hg : 0 < D.law.probEvent {i | D.cohort i = some w.g})
    (hc : 0 < D.law.probEvent {i | D.cohort i = w.control})
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (target_base : effect D (some w.g) hg w.b = 0)
    (control_base : effect D w.control hc w.b = 0)
    (control_post : effect D w.control hc w.t = 0)
    (parallel : mean D (some w.g) hg (D.potential none w.t - D.potential none w.b) =
      mean D w.control hc (D.potential none w.t - D.potential none w.b)) :
    mean D (some w.g) hg (D.observed w.t - D.observed w.b) -
      mean D w.control hc (D.observed w.t - D.observed w.b) =
    effect D (some w.g) hg w.t := by
  rw [change_eq D (some w.g) hg w.b w.t consistent,
    change_eq D w.control hc w.b w.t consistent, parallel, target_base, control_base, control_post]
  ring

/-- The observed long difference identifies the target cohort's average effect
at follow-up under consistency, bounded anticipation and parallel untreated changes. -/
theorem did_eq_att
    (hg : 0 < D.law.probEvent {i | D.cohort i = some w.g})
    (hc : 0 < D.law.probEvent {i | D.cohort i = w.control})
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (anticipation : ∀ s k i, D.cohort i = some k → s + w.a < k →
      D.potential (some k) s i = D.potential none s i)
    (parallel : mean D (some w.g) hg (D.potential none w.t - D.potential none w.b) =
      mean D w.control hc (D.potential none w.t - D.potential none w.b)) :
    mean D (some w.g) hg (D.observed w.t - D.observed w.b) -
      mean D w.control hc (D.observed w.t - D.observed w.b) =
    mean D (some w.g) hg (D.potential (some w.g) w.t - D.potential none w.t) := by
  have clean (s : ℤ) (hs : s ≤ w.t) : effect D w.control hc s = 0 := by
    apply effect_eq_zero
    intro i hi
    cases hk : w.control with
    | none => rfl
    | some k =>
      exact anticipation s k i (hi.trans hk) (w.safe_at hs k hk)
  have hb := w.before
  have ht := w.after
  exact did_eq_att_of_means D w hg hc consistent
    (effect_eq_zero D _ hg _ fun i hi ↦ anticipation w.b w.g i hi w.before)
    (clean w.b (by omega)) (clean w.t le_rfl) parallel

/-- Classical two-period DiD. Cohort 1 adopts at follow-up, the comparison cohort
never adopts, and the target has zero mean treatment effect at baseline. -/
theorem twoPeriod_eq_att
    (hg : 0 < D.law.probEvent {i | D.cohort i = some 1})
    (hc : 0 < D.law.probEvent {i | D.cohort i = none})
    (consistent : ∀ s, s = 0 ∨ s = 1 → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (baseline : effect D (some 1) hg 0 = 0)
    (parallel : mean D (some 1) hg (D.potential none 1 - D.potential none 0) =
      mean D none hc (D.potential none 1 - D.potential none 0)) :
    mean D (some 1) hg (D.observed 1 - D.observed 0) -
      mean D none hc (D.observed 1 - D.observed 0) =
    effect D (some 1) hg 1 :=
  did_eq_att_of_means D ⟨1, none, 0, 1, 0, by decide, le_rfl, by simp⟩ hg hc
    consistent baseline (effect_eq_zero D none hc 0 fun _ _ ↦ rfl)
    (effect_eq_zero D none hc 1 fun _ _ ↦ rfl) parallel

end MathEconLib.Examples.Econometrics.StaggeredDiD
