/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Econometrics.AlreadyTreated
import MathEconLibExamples.Econometrics.DiDEventStudy

/-! # Staggered DiD compatibility and anticipation boundary checks -/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Examples.Econometrics.StaggeredDiD

-- At follow-up in 2008 with one period of anticipation, 2010 is safe and 2009 is not.
example : ∃ w : Window, w.g = 2006 ∧ w.b = 2004 ∧ w.t = 2008 ∧ w.a = 1 ∧
    w.control = some 2010 :=
  ⟨⟨2006, some 2010, 2004, 2008, 1, by decide, by decide, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩

example : ∃ w : Window, w.g = 2006 ∧ w.b = 2004 ∧ w.t = 2008 ∧ w.a = 1 ∧
    w.control = none :=
  ⟨⟨2006, none, 2004, 2008, 1, by decide, by decide, by simp⟩, rfl, rfl, rfl, rfl, rfl⟩

example (w : Window) (ht : w.t = 2008) (ha : w.a = 1) : w.control ≠ some 2009 := by
  intro h
  have hs := w.safe 2009 h
  omega

example {Ω : Type*} [Fintype Ω] (D : Panel Ω) (w : Window)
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
    mean D (some w.g) hg (D.potential (some w.g) w.t - D.potential none w.t) :=
  did_eq_att D w hg hc consistent anticipation parallel

-- The 2 × 2 specialization requires only no anticipation in the target mean at baseline.
example {Ω : Type*} [Fintype Ω] (D : Panel Ω)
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
  twoPeriod_eq_att D hg hc consistent baseline parallel

section AlreadyTreated

variable {Ω : Type*} [Fintype Ω] (D : Panel Ω) (w : AlreadyTreatedWindow)
    (hl : 0 < D.law.probEvent {i | D.cohort i = some w.late})
    (he : 0 < D.law.probEvent {i | D.cohort i = some w.early})
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (baseline : effect D (some w.late) hl w.b = 0)
    (parallel : mean D (some w.late) hl (D.potential none w.t - D.potential none w.b) =
      mean D (some w.early) he (D.potential none w.t - D.potential none w.b))

include consistent baseline parallel

example :
    mean D (some w.late) hl (D.observed w.t - D.observed w.b) -
      mean D (some w.early) he (D.observed w.t - D.observed w.b) =
    effect D (some w.late) hl w.t -
      (effect D (some w.early) he w.t - effect D (some w.early) he w.b) :=
  alreadyTreated_eq D w hl he consistent baseline parallel

example :
    (mean D (some w.late) hl (D.observed w.t - D.observed w.b) -
      mean D (some w.early) he (D.observed w.t - D.observed w.b) =
      effect D (some w.late) hl w.t) ↔
    effect D (some w.early) he w.t = effect D (some w.early) he w.b :=
  alreadyTreated_eq_att_iff D w hl he consistent baseline parallel

end AlreadyTreated

-- Instantiate the aggregation theorem at population cohort shares.
example {Ω : Type*} [Fintype Ω] {D : Panel Ω} {G : Finset ℤ} {lag : ℕ}
    (S : EventStudy D G lag) (hG : G.Nonempty)
    (consistent : ∀ s i, D.observed s i = D.potential (D.cohort i) s i)
    (anticipation : ∀ s k i, D.cohort i = some k → s + S.a < k →
      D.potential (some k) s i = D.potential none s i)
    (parallel : ∀ g : G,
      mean D (some g.val) (S.target_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g)) =
      mean D (S.control g) (S.control_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g))) :
    (S.shares hG).expect S.contrast =
      (S.shares hG).expect (fun g ↦ effect D (some g.val) (S.target_pos g) (g.val + lag)) :=
  S.weightedContrast_eq (S.shares hG) consistent anticipation parallel
