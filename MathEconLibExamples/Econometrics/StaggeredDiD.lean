/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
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
bounded anticipation. The panel here has no sampling or estimation layer.

The calendar follows [Lean DiD](https://github.com/vaguiarl/lean-did). Observation
coverage and within-stratum sampling are implicit in the choice of a complete panel.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω]

/-- One population, with outcomes indexed by date and potential adoption history. -/
structure Panel (Ω : Type*) [Fintype Ω] where
  law : FinDist Ω
  cohort : Ω → Option ℤ
  observed : ℤ → Ω → ℝ
  potential : Option ℤ → ℤ → Ω → ℝ

/-- The target adopts at `g` between baseline `b` and follow-up `t`. With `a` periods of
possible anticipation, the target must be unaffected at baseline. The control must
be never treated or outside its anticipation window through follow-up. -/
structure Window where
  g : ℤ
  control : Option ℤ
  b : ℤ
  t : ℤ
  a : ℕ
  before : b + a < g
  after : g ≤ t
  safe : ∀ k, control = some k → t + a < k

/-- A control cannot also be the target cohort. -/
theorem Window.distinct (w : Window) : w.control ≠ some w.g := by
  intro h
  have hs := w.safe w.g h
  have ht := w.after
  omega

variable (D : Panel Ω) (w : Window)

/-- A group mean requires a positive-mass conditioning event. -/
noncomputable def mean (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (f : Ω → ℝ) : ℝ :=
  (D.law.conditionalOn {i | D.cohort i = c} h).expect f

/-- A conditional mean only depends on values in its cohort. -/
theorem mean_congr (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    {f g : Ω → ℝ} (he : ∀ i, D.cohort i = c → f i = g i) :
    mean D c h f = mean D c h g := by
  unfold mean
  rw [FinDist.expect_conditionalOn, FinDist.expect_conditionalOn]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [he i (Finset.mem_filter.mp hi).2]

/-- The conditional mean of a difference is the difference of conditional means. -/
theorem mean_sub (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (f g : Ω → ℝ) : mean D c h (f - g) = mean D c h f - mean D c h g := by
  simp only [mean, FinDist.expect_eq_sum, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- The mean effect of a cohort's own adoption history relative to never adopting. -/
noncomputable def effect (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (s : ℤ) : ℝ :=
  mean D c h (D.potential c s - D.potential none s)

/-- Equal potential outcomes in a cohort imply a zero mean effect. -/
theorem effect_eq_zero (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (s : ℤ) (he : ∀ i, D.cohort i = c → D.potential c s i = D.potential none s i) :
    effect D c h s = 0 := by
  rw [effect, mean_sub, mean_congr D c h he, sub_self]

/-- Consistency decomposes each observed change into its untreated change and the
change in its own treatment effect. This holds even for previously treated cohorts. -/
theorem change_eq (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (b t : ℤ) (consistent : ∀ s, s = b ∨ s = t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i) :
    mean D c h (D.observed t - D.observed b) =
      mean D c h (D.potential none t - D.potential none b) +
        (effect D c h t - effect D c h b) := by
  have obs (s : ℤ) (hs : s = b ∨ s = t) :
      mean D c h (D.observed s) = mean D c h (D.potential c s) :=
    mean_congr D c h fun i hi ↦ by rw [consistent s hs i, hi]
  simp only [effect, mean_sub, obs t (.inr rfl), obs b (.inl rfl)]
  ring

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
      have ht := w.safe k hk
      exact anticipation s k i (hi.trans hk) (by omega)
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
