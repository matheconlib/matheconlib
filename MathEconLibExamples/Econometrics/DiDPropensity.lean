/-
Copyright (c) 2027 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLibExamples.Econometrics.DiDComparison

/-!
# Propensity in a finite panel comparison

A comparison selects the target cohort and an eligible control pool from the original panel.
The prior target share and the two covariate laws determine the conditional probability of
target membership given the stratum and membership in either arm. This probability is defined
on every stratum of positive combined mass, including strata with no controls. One-sided
overlap ensures the control arm can be reweighted by normalized odds to match the target.

This specializes the weighting formula in Baker, Callaway, Cunningham, Goodman-Bacon and
Sant'Anna (2026),
[Difference-in-Differences Designs: A Practitioner's Guide](https://psantanna.com/files/DiD_JEL.pdf),
Section 5.2.4, to Victor H. Aguiar's finite panel. Tetsuya Kaji suggested the panel
interpretation and the mass identity for empty strata in #2008.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Comparison

open Adjustment Strata

variable {Ω X : Type*} [Fintype Ω] [Fintype X] {D : Panel Ω} (C : Comparison D)

/-- The prior target share among the units included in the comparison. -/
def targetShare : ℝ :=
  D.law.probEvent {i | D.cohort i = some C.g} /
    (D.law.probEvent {i | D.cohort i = some C.g} +
      D.law.probEvent {i | C.pool (D.cohort i) = true})

variable (x : Ω → X) (s : X)

open Classical in
/-- The target share among included units in stratum `s`, set to zero for an empty stratum. -/
def panelPropensity : ℝ :=
  D.law.probEvent ({i | D.cohort i = some C.g} ∩ {i | x i = s}) /
    D.law.probEvent {i | (D.cohort i = some C.g ∨ C.pool (D.cohort i) = true) ∧ x i = s}

private theorem mass_ratio {g c : ℝ} (hg : 0 < g) (hc : 0 < c) (u v : ℝ) :
    g / (g + c) * (u / g) / (g / (g + c) * (u / g) + (1 - g / (g + c)) * (v / c)) =
      u / (u + v) := by
  rw [one_sub_div (add_pos hg hc).ne', add_sub_cancel_left, div_mul_eq_mul_div,
    mul_div_cancel₀ _ hg.ne', div_mul_eq_mul_div, mul_div_cancel₀ _ hc.ne', ← add_div,
    div_div_div_cancel_right₀ (add_pos hg hc).ne']

/-- With the panel prior, the propensity computed from the two arm marginals is exactly
the panel mass ratio. Both sides vanish in a stratum absent from both arms. -/
theorem propensity_eq_panelPropensity :
    propensity (marginal C.target x) (marginal C.controls x) C.targetShare s =
      C.panelPropensity x s := by
  classical
  rw [propensity, targetShare, marginal_apply, marginal_apply, target, controls,
    FinDist.probEvent_conditionalOn, FinDist.probEvent_conditionalOn, mass_ratio C.hg C.hc,
    panelPropensity]
  have disjoint : C.pool (some C.g) ≠ true := fun hg ↦
    (C.safe _ hg).not_ge (C.after.trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)))
  congr 1
  rw [FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : D.cohort i = some C.g <;> simp [hi, disjoint]

open Classical in
/-- In any positive-mass stratum of the comparison, the propensity is the conditional
probability of target membership. This identity requires no overlap. -/
theorem propensity_eq_conditionalOn (hs : 0 < D.law.probEvent
    {i | (D.cohort i = some C.g ∨ C.pool (D.cohort i) = true) ∧ x i = s}) :
    propensity (marginal C.target x) (marginal C.controls x) C.targetShare s =
      (D.law.conditionalOn _ hs).probEvent {i | D.cohort i = some C.g} := by
  rw [C.propensity_eq_panelPropensity, panelPropensity, FinDist.probEvent_conditionalOn]
  congr 1
  rw [FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : D.cohort i = some C.g <;> simp [hi]

/-- With controls in every target-supported stratum, normalizing panel odds by their
control expectation recovers the target-to-control covariate density ratio. -/
theorem normalized_panel_odds_eq (h : Overlap (marginal C.target x) (marginal C.controls x)) :
    (C.panelPropensity x s / (1 - C.panelPropensity x s)) /
      (marginal C.controls x).expect (fun y ↦ C.panelPropensity x y / (1 - C.panelPropensity x y)) =
        ratio (marginal C.target x) (marginal C.controls x) s := by
  simpa only [C.propensity_eq_panelPropensity] using
    normalized_propensity_odds_eq _ _ (π := C.targetShare) (div_pos C.hg (add_pos C.hg C.hc))
      ((div_lt_one (add_pos C.hg C.hc)).mpr (lt_add_of_pos_right _ C.hc)) h s

end MathEconLib.Examples.Econometrics.StaggeredDiD.Comparison
