/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.ConditionalExpect
import MathEconLibExamples.Econometrics.StaggeredDiD.IntegralChange

/-!
# Finite panel means and treatment effects

Consistency decomposes observed changes for any cohort into untreated changes and
changes in treatment effects. No comparison calendar or control eligibility is assumed.
-/

@[expose] public section

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Probability MeasureTheory

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω]

/-- One population, with outcomes indexed by date and potential adoption history. -/
structure Panel (Ω : Type*) [Fintype Ω] where
  law : FinDist Ω
  cohort : Ω → Option ℤ
  observed : ℤ → Ω → ℝ
  potential : Option ℤ → ℤ → Ω → ℝ

variable (D : Panel Ω)

/-- A group mean requires a positive-mass conditioning event. -/
noncomputable def mean (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (f : Ω → ℝ) : ℝ :=
  (D.law.conditionalOn {i | D.cohort i = c} h).expect f

/-- A conditional mean only depends on values in its cohort. -/
theorem mean_congr (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    {f g : Ω → ℝ} (he : ∀ i, D.cohort i = c → f i = g i) :
    mean D c h f = mean D c h g :=
  FinDist.expect_conditionalOn_congr D.law {i | D.cohort i = c} h he

/-- The conditional mean of a difference is the difference of conditional means. -/
theorem mean_sub (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (f g : Ω → ℝ) : mean D c h (f - g) = mean D c h f - mean D c h g :=
  FinDist.expect_sub (D.law.conditionalOn {i | D.cohort i = c} h) f g

/-- The mean effect of a cohort's own adoption history relative to never adopting. -/
noncomputable def effect (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (s : ℤ) : ℝ :=
  mean D c h (D.potential c s - D.potential none s)

/-- Equal potential outcomes in a cohort imply a zero mean effect. -/
theorem effect_eq_zero (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (s : ℤ) (he : ∀ i, D.cohort i = c → D.potential c s i = D.potential none s i) :
    effect D c h s = 0 := by
  rw [effect, mean_sub, mean_congr D c h he, sub_self]

/-- At a fixed date, consistency equates the observed outcome with selection by adoption cohort. -/
theorem observed_eq_select (t : ℤ)
    (consistent : ∀ i, D.observed t i = D.potential (D.cohort i) t i) :
    D.observed t = PotentialResponse.select (fun g i ↦ D.potential g t i) D.cohort :=
  funext consistent

/-- Consistency decomposes each observed change into its untreated change and the
change in its own treatment effect. This holds even for previously treated cohorts. -/
theorem change_eq (c : Option ℤ) (h : 0 < D.law.probEvent {i | D.cohort i = c})
    (b t : ℤ) (consistent : ∀ s, s = b ∨ s = t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i) :
    mean D c h (D.observed t - D.observed b) =
      mean D c h (D.potential none t - D.potential none b) +
        (effect D c h t - effect D c h b) := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let P := D.law.conditionalOn {i | D.cohort i = c} h
  let Y : ℤ → PotentialResponse (Option ℤ) Ω ℝ := fun s g i ↦ D.potential g s i
  have he (s : ℤ) : effect D c h s =
      mean D c h (fun i ↦ (Y s).select D.cohort i - D.potential none s i) := by
    unfold effect
    apply mean_congr
    intro i hi
    simp only [Pi.sub_apply, PotentialResponse.select_apply, hi, Y]
  rw [he t, he b, ← mean_sub]
  simp only [mean, FinDist.expect_eq_integral, Pi.sub_apply]
  exact integral_change P.toMeasure (Y b) (Y t) D.cohort (fun _ ↦ none)
    (D.observed b) (D.observed t)
    (Filter.Eventually.of_forall (congrFun (observed_eq_select D b (consistent b (.inl rfl)))))
    (Filter.Eventually.of_forall (congrFun (observed_eq_select D t (consistent t (.inr rfl)))))
    (P.integrable_toMeasure _) (P.integrable_toMeasure _)

/-- With parallel untreated trends and no baseline effect on the target, the bias
from using any comparison cohort is minus the change in its mean effect. -/
theorem contrast_eq_effect_sub_change (g k : Option ℤ)
    (hg : 0 < D.law.probEvent {i | D.cohort i = g})
    (hk : 0 < D.law.probEvent {i | D.cohort i = k}) (b t : ℤ)
    (consistent : ∀ s, s = b ∨ s = t → ∀ i,
      D.observed s i = D.potential (D.cohort i) s i)
    (baseline : effect D g hg b = 0)
    (parallel : mean D g hg (D.potential none t - D.potential none b) =
      mean D k hk (D.potential none t - D.potential none b)) :
    mean D g hg (D.observed t - D.observed b) - mean D k hk (D.observed t - D.observed b) =
      effect D g hg t - (effect D k hk t - effect D k hk b) := by
  rw [change_eq D g hg b t consistent, change_eq D k hk b t consistent, parallel,
    baseline, sub_zero, add_sub_add_left_eq_sub]

end MathEconLib.Examples.Econometrics.StaggeredDiD
