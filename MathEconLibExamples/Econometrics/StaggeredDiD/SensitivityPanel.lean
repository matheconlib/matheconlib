/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
public import MathEconLibExamples.Econometrics.StaggeredDiD.Calendar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# One target cohort and several comparison cohorts

Fix the population, adoption dates and the entire observed panel. For each control the
observed difference in changes equals the target ATT plus a difference in untreated trends.
All comparisons share the same unobserved target mean. A single completion of the panel
must therefore work for every control. The completion below starts from observations alone.

This is a sensitivity extension of the single-comparison calculation in `StaggeredDiD`.
For group-time comparisons, see Callaway and Sant'Anna (2021),
[Difference-in-Differences with multiple time periods](https://doi.org/10.1016/j.jeconom.2020.12.001),
Theorem 1. For sensitivity to deviations from parallel trends, see Rambachan and Roth (2023),
[A More Credible Approach to Parallel Trends](https://doi.org/10.1093/restud/rdad018).
Here the restrictions are separate level bounds on long differences for the same target,
dates and outcome.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {Ω C : Type*} [Fintype Ω] {D : Panel Ω}

/-- A common target and interval with positive target and control cohort masses.
Repeated control labels add no information. A missing control pool supplies no constraints. -/
structure Design (D : Panel Ω) (C : Type*) where
  g : ℤ
  b : ℤ
  t : ℤ
  a : ℕ
  control : C → Option ℤ
  before : b + a < g
  after : g ≤ t
  safe : ∀ c k, control c = some k → t + a < k
  hg : 0 < D.law.probEvent {i | D.cohort i = some g}
  hc : ∀ c, 0 < D.law.probEvent {i | D.cohort i = control c}

/-- A candidate potential outcome schedule, with `none` for never adopting. -/
abbrev Schedule (Ω : Type*) := Option ℤ → ℤ → Ω → ℝ

namespace Design

variable (A : Design D C)

/-- Each comparison separately satisfies the original calendar contract. -/
def window (c : C) : Window :=
  ⟨A.g, A.control c, A.b, A.t, A.a, A.before, A.after, A.safe c⟩

/-- The response schedule agrees with all recorded outcomes. -/
def Consistent (D : Panel Ω) (Y : Schedule Ω) : Prop :=
  ∀ s i, D.observed s i = Y (D.cohort i) s i

/-- At dates outside the anticipation window the realized cohort is unaffected. -/
def Limited (Y : Schedule Ω) : Prop :=
  ∀ s k i, D.cohort i = some k → s + A.a < k → Y (some k) s i = Y none s i

/-- The observable target-minus-control difference in changes. -/
noncomputable def contrast (c : C) : ℝ :=
  mean D (some A.g) A.hg (D.observed A.t - D.observed A.b) -
    mean D (A.control c) (A.hc c) (D.observed A.t - D.observed A.b)

/-- The difference in never-adoption trends, with the same sign as the contrast. -/
noncomputable def gap (Y : Schedule Ω) (c : C) : ℝ :=
  mean D (some A.g) A.hg (Y none A.t - Y none A.b) -
    mean D (A.control c) (A.hc c) (Y none A.t - Y none A.b)

/-- The target group-time ATT under the candidate schedule. -/
noncomputable def att (Y : Schedule Ω) : ℝ :=
  effect { D with potential := Y } (some A.g) A.hg A.t

/-- The observed target cohort's follow-up mean. -/
noncomputable def post : ℝ := mean D (some A.g) A.hg (D.observed A.t)

/-- Under the calendar and causal restrictions, deviations from parallel trends enter
the gap in observed changes additively. No parallel trends assumption is needed. -/
theorem contrast_eq {Y : Schedule Ω} (h : Consistent D Y) (ha : A.Limited Y) (c : C) :
    A.contrast c = A.att Y + A.gap Y c := by
  let P := { D with potential := Y }
  have hc : ∀ s, s = A.b ∨ s = A.t → ∀ i,
      P.observed s i = P.potential (P.cohort i) s i := fun s _ i => h s i
  have clean (s : ℤ) (hs : s ≤ A.t) : effect P (A.control c) (A.hc c) s = 0 := by
    apply effect_eq_zero
    intro i hi
    cases hk : A.control c with
    | none => rfl
    | some k => exact ha s k i (hi.trans hk) ((A.window c).safe_at hs k hk)
  have hbase : effect P (some A.g) A.hg A.b = 0 :=
    effect_eq_zero P _ A.hg _ fun i hi => ha A.b A.g i hi A.before
  have hb := A.before
  have ht := A.after
  change mean P (some A.g) A.hg (P.observed A.t - P.observed A.b) -
      mean P (A.control c) (A.hc c) (P.observed A.t - P.observed A.b) =
    effect P (some A.g) A.hg A.t +
      (mean P (some A.g) A.hg (P.potential none A.t - P.potential none A.b) -
       mean P (A.control c) (A.hc c) (P.potential none A.t - P.potential none A.b))
  rw [change_eq P _ A.hg A.b A.t hc, change_eq P _ (A.hc c) A.b A.t hc,
    hbase, clean A.t le_rfl, clean A.b (by omega)]
  ring

/-- The two contrasts differ only through the controls' *observed* changes. -/
theorem contrast_sub (c d : C) :
    A.contrast c - A.contrast d =
      mean D (A.control d) (A.hc d) (D.observed A.t - D.observed A.b) -
      mean D (A.control c) (A.hc c) (D.observed A.t - D.observed A.b) := by
  unfold contrast
  ring

/-- Set the target cohort's untreated follow-up outcome to a common value. The same
value is assigned to other hypothetical adoption dates there. Everywhere else use the
observations, including at the realized adoption date. -/
noncomputable def completion (θ : ℝ) : Schedule Ω := fun h s i =>
  if D.cohort i = some A.g ∧ s = A.t ∧ h ≠ some A.g then A.post - θ else D.observed s i

theorem completion_consistent (θ : ℝ) : Consistent D (A.completion θ) := by
  intro s i
  unfold completion
  rw [ite_eq_right (fun h => h.2.2 h.1)]

/-- This particular witness also respects the stronger timing restriction for every
hypothetical adoption date, including adoption dates other than the unit's own. -/
theorem completion_all_dates (θ : ℝ) (s k : ℤ) (i : Ω) (hs : s + A.a < k) :
    A.completion θ (some k) s i = A.completion θ none s i := by
  by_cases h : k = A.g
  · subst k
    have ht := A.after
    have hne : s ≠ A.t := by omega
    simp [completion, hne]
  · simp [completion, h]

theorem completion_limited (θ : ℝ) : A.Limited (A.completion θ) :=
  fun s k i _ hs => A.completion_all_dates θ s k i hs

/-- Under consistency, only the untreated target follow-up mean is missing from ATT. -/
theorem att_eq {Y : Schedule Ω} (h : Consistent D Y) :
    A.att Y = A.post - mean D (some A.g) A.hg (Y none A.t) := by
  change mean D (some A.g) A.hg (Y (some A.g) A.t - Y none A.t) = _
  rw [mean_sub]
  have he : mean D (some A.g) A.hg (Y (some A.g) A.t) = A.post :=
    mean_congr D _ A.hg fun i hi => by rw [h A.t i, hi]
  rw [he]

/-- Every candidate effect can be realized while retaining the entire observed panel. -/
theorem att_completion (θ : ℝ) : A.att (A.completion θ) = θ := by
  rw [A.att_eq (A.completion_consistent θ)]
  have he : mean D (some A.g) A.hg (A.completion θ none A.t) = A.post - θ := by
    apply FinDist.expect_conditionalOn_of_forall_mem
    intro i hi
    change D.cohort i = some A.g at hi
    simp [completion, hi]
  rw [he]
  ring

end Design
end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
