/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
import Mathlib.Tactic.Ring

/-!
# A late cohort compared with an already-treated cohort

This single two-date contrast equals the late cohort's ATT minus the change in the
early cohort's ATT. The assumptions are consistency, equal mean untreated changes,
and a zero mean anticipatory effect for the late cohort at baseline. Early treatment
effects may vary over time. The calendar records `early ≤ b < late ≤ t`.

## References

Andrew Goodman-Bacon (2021), *Difference-in-differences with variation in treatment
timing*, Journal of Econometrics 225(2), 254–277, equation (14c).
[DOI: 10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014).
We specialize the comparison to two individual dates and finite conditional means.
The full two-way fixed effects decomposition and statistical inference are outside this example.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

/-- Both cohorts are treated at follow-up. Only the early cohort is treated at baseline. -/
structure AlreadyTreatedWindow where
  early : ℤ
  late : ℤ
  b : ℤ
  t : ℤ
  early_treated : early ≤ b
  before : b < late
  after : late ≤ t

variable {Ω : Type*} [Fintype Ω] (D : Panel Ω) (w : AlreadyTreatedWindow)
    (hl : 0 < D.law.probEvent {i | D.cohort i = some w.late})
    (he : 0 < D.law.probEvent {i | D.cohort i = some w.early})
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (baseline : effect D (some w.late) hl w.b = 0)
    (parallel : mean D (some w.late) hl (D.potential none w.t - D.potential none w.b) =
      mean D (some w.early) he (D.potential none w.t - D.potential none w.b))

include consistent baseline parallel

/-- The already-treated comparison subtracts the early cohort's change in effects. -/
theorem alreadyTreated_eq :
    mean D (some w.late) hl (D.observed w.t - D.observed w.b) -
      mean D (some w.early) he (D.observed w.t - D.observed w.b) =
    effect D (some w.late) hl w.t -
      (effect D (some w.early) he w.t - effect D (some w.early) he w.b) := by
  rw [change_eq D (some w.late) hl w.b w.t consistent,
    change_eq D (some w.early) he w.b w.t consistent, baseline, parallel]
  ring

/-- Under the maintained assumptions, the contrast identifies the late ATT exactly
when the early cohort's mean treatment effect is unchanged across the two dates. -/
theorem alreadyTreated_eq_att_iff :
    (mean D (some w.late) hl (D.observed w.t - D.observed w.b) -
      mean D (some w.early) he (D.observed w.t - D.observed w.b) =
      effect D (some w.late) hl w.t) ↔
    effect D (some w.early) he w.t = effect D (some w.early) he w.b := by
  rw [alreadyTreated_eq D w hl he consistent baseline parallel]
  simp only [sub_eq_self, sub_eq_zero]

end MathEconLib.Examples.Econometrics.StaggeredDiD
