/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.Ring

/-!
# Finite panel means and treatment effects

Consistency decomposes observed changes for any cohort into untreated changes and
changes in treatment effects. No comparison calendar or control eligibility is assumed.
-/

@[expose] public section

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Probability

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
  have obs (s : ℤ) (hs : s = b ∨ s = t) :
      mean D c h (D.observed s) = mean D c h (D.potential c s) := by
    rw [observed_eq_select D s (consistent s hs)]
    exact mean_congr D c h fun i hi ↦ by simp only [PotentialResponse.select_apply, hi]
  simp only [effect, mean_sub, obs t (.inr rfl), obs b (.inl rfl)]
  ring

end MathEconLib.Examples.Econometrics.StaggeredDiD
