/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.DifferenceInDifferences
public import MathEconLib.Probability.FinDist.Measure
public import MathEconLibExamples.Econometrics.AlreadyTreated
public import MathEconLibExamples.Econometrics.DiDComparison

/-!
# Results of #598 from the shared difference-in-differences module

The statements are those of #598, for its finite `Panel`. `mean_eq` and `effect_eq` connect the
panel's conditional means to integrals, where each cohort has positive probability as in #598.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathEconLib.Probability MathEconLib.CausalInference
open MathEconLib.Examples.Econometrics.StaggeredDiD

namespace DiDMigrationTest

section
variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- The law of units conditional on a cohort. -/
noncomputable def cohortLaw (D : Panel Ω) (c : Option ℤ) : Measure Ω :=
  D.law.toMeasure[|D.cohort ⁻¹' {c}]

instance (D : Panel Ω) (c : Option ℤ) : IsFiniteMeasure (cohortLaw D c) := by
  unfold cohortLaw; infer_instance

theorem mean_eq (D : Panel Ω) (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (f : Ω → ℝ) : mean D c h f = ∫ i, f i ∂cohortLaw D c := by
  rw [mean, FinDist.expect_eq_integral, FinDist.toMeasure_conditionalOn _ .of_discrete]
  rfl

/-- The potential outcomes of a finite panel, indexed by date first. -/
def response (D : Panel Ω) : ℤ → PotentialResponse (Option ℤ) Ω ℝ := fun s r ↦ D.potential r s

theorem effect_eq (D : Panel Ω) (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (s : ℤ) :
    effect D c h s = ∫ i, (response D s).effect D.cohort (fun _ ↦ none) i ∂cohortLaw D c := by
  rw [effect, mean_eq]
  have hc : ∀ᵐ i ∂cohortLaw D c, D.cohort i = c :=
    ae_cond_of_forall_mem .of_discrete fun _ hi ↦ hi
  refine integral_congr_ae (hc.mono fun i hi ↦ ?_)
  simp [response, PotentialResponse.effect, hi]

theorem change_eq_aux (D : Panel Ω) (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (b t : ℤ) (consistent : ∀ s, s = b ∨ s = t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i) :
    mean D c h (D.observed t - D.observed b) =
      mean D c h (D.potential none t - D.potential none b) +
        (effect D c h t - effect D c h b) := by
  rw [effect_eq, effect_eq, ← integral_sub .of_finite .of_finite, mean_eq, mean_eq]
  simp only [← PotentialResponse.effect_sub]
  exact PotentialResponse.integral_eq (Y := response D t - response D b) (G := D.cohort)
    (H := fun _ ↦ none) (.of_forall fun i ↦ by
      simp [response, consistent b (.inl rfl) i, consistent t (.inr rfl) i]) .of_finite .of_finite

theorem finite_did_aux (D : Panel Ω) (c d : Option ℤ) {b t : ℤ}
    (hc : 0 < D.law.probEvent {i | D.cohort i = c}) (hd : 0 < D.law.probEvent {i | D.cohort i = d})
    (consistent : ∀ s, s = b ∨ s = t → ∀ i, D.observed s i = D.potential (D.cohort i) s i) :
    mean D c hc (D.observed t - D.observed b) - mean D d hd (D.observed t - D.observed b) =
      (mean D c hc (D.potential none t - D.potential none b) -
        mean D d hd (D.potential none t - D.potential none b)) +
      ((effect D c hc t - effect D c hc b) - (effect D d hd t - effect D d hd b)) := by
  have hs (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c}) :
      effect D c h t - effect D c h b = ∫ i, ((response D t).effect D.cohort (fun _ ↦ none) i -
        (response D b).effect D.cohort (fun _ ↦ none) i) ∂cohortLaw D c := by
    rw [effect_eq, effect_eq, ← integral_sub .of_finite .of_finite]
  rw [hs, hs]
  simp only [mean_eq]
  exact DifferenceInDifferences.did_eq (Y := response D) (G := D.cohort) (H := fun _ ↦ none)
    (.of_forall (consistent b (.inl rfl))) (.of_forall (consistent t (.inr rfl)))
    .of_finite .of_finite
end

variable {Ω : Type*} [Fintype Ω]

/-- `change_eq` in #598, from the one-group result for the schedule of changes. In #598 and
#1327, the two-cohort results are proved from this statement, so replacing its proof is enough to
migrate them. -/
theorem change_eq (D : Panel Ω) (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (b t : ℤ) (consistent : ∀ s, s = b ∨ s = t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i) :
    mean D c h (D.observed t - D.observed b) =
      mean D c h (D.potential none t - D.potential none b) +
        (effect D c h t - effect D c h b) :=
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  change_eq_aux D c h b t consistent

/-- The two-cohort identity behind #598 and #1327, with no calendar condition. -/
theorem finite_did (D : Panel Ω) (c d : Option ℤ) {b t : ℤ}
    (hc : 0 < D.law.probEvent {i | D.cohort i = c}) (hd : 0 < D.law.probEvent {i | D.cohort i = d})
    (consistent : ∀ s, s = b ∨ s = t → ∀ i, D.observed s i = D.potential (D.cohort i) s i) :
    mean D c hc (D.observed t - D.observed b) - mean D d hd (D.observed t - D.observed b) =
      (mean D c hc (D.potential none t - D.potential none b) -
        mean D d hd (D.potential none t - D.potential none b)) +
      ((effect D c hc t - effect D c hc b) - (effect D d hd t - effect D d hd b)) :=
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  finite_did_aux D c d hc hd consistent

/-- `did_eq_att_of_means` in #598. -/
theorem did_eq_att_of_means (D : Panel Ω) (w : Window)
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
  rw [finite_did D _ _ hg hc consistent, target_base, control_base, control_post, parallel]
  ring

/-- `alreadyTreated_eq` in #598. -/
theorem alreadyTreated_eq (D : Panel Ω) (w : AlreadyTreatedWindow)
    (hl : 0 < D.law.probEvent {i | D.cohort i = some w.late})
    (he : 0 < D.law.probEvent {i | D.cohort i = some w.early})
    (consistent : ∀ s, s = w.b ∨ s = w.t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (baseline : effect D (some w.late) hl w.b = 0)
    (parallel : mean D (some w.late) hl (D.potential none w.t - D.potential none w.b) =
      mean D (some w.early) he (D.potential none w.t - D.potential none w.b)) :
    mean D (some w.late) hl (D.observed w.t - D.observed w.b) -
      mean D (some w.early) he (D.observed w.t - D.observed w.b) =
    effect D (some w.late) hl w.t -
      (effect D (some w.early) he w.t - effect D (some w.early) he w.b) := by
  rw [finite_did D _ _ hl he consistent, baseline, parallel]
  ring

/-- The step from a counterfactual value to the ATT in #598's covariate-adjusted comparison. Each
adjustment (regression, weighting, or doubly robust) supplies its own `c`. -/
theorem adjusted_step {D : Panel Ω} (C : Comparison D) {X : Type*} [Fintype X] (x : Ω → X)
    (h : C.Valid x) (c : ℝ) :
    C.target.expect C.change - c = C.att + (C.target.expect C.untreated - c) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  have hb := effect_eq_zero D (some C.g) C.hg C.b
    (fun i hi ↦ h.anticipation _ _ _ hi C.before)
  have key := DifferenceInDifferences.integral_change_sub_eq (ν := cohortLaw D (some C.g))
    (Y := response D) (G := D.cohort) (H := fun _ ↦ none) (obs := D.observed) (b := C.b) (t := C.t)
    (.of_forall (h.consistent _ (.inl rfl))) (.of_forall (h.consistent _ (.inr rfl)))
    .of_finite .of_finite .of_finite (by rw [← effect_eq D _ C.hg, hb]) c
  rw [← effect_eq D _ C.hg] at key
  have e1 : C.target.expect C.change = _ := mean_eq D _ C.hg C.change
  have e2 : C.target.expect C.untreated = _ := mean_eq D _ C.hg C.untreated
  rw [e1, e2]
  exact key

end DiDMigrationTest
