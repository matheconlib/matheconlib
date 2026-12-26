/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Household
public import Mathlib.Analysis.Convex.Deriv

import Mathlib.Tactic.Linarith

/-!
# Education choice in the Galor–Weil household problem

For the household block in Galor and Weil (2000), equations (4)–(10), the
boundary-aware education condition in equation (9) and a supporting tangent give
global optimality of human capital per unit of child-rearing time. Strict
concavity yields uniqueness conditional on a finite point satisfying that
condition. The derivative formulation permits a one-sided derivative at zero;
existence of such a point remains a separate premise.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil.Parent

/-- Equation (9), with the weak inequality at the nonnegative education boundary. -/
def EducationFOC (τq τe eStar hStar d : ℝ) : Prop :=
  childCost τq τe eStar * d - τe * hStar ≤ 0 ∧
    eStar * (childCost τq τe eStar * d - τe * hStar) = 0

/-- Strict concavity supplies the strict tangent inequality even at education zero;
a one-sided derivative on the feasible half-line suffices. -/
theorem strict_education_tangent {h : ℝ → ℝ} {eStar d : ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) h) (hes : 0 ≤ eStar)
    (hd : HasDerivWithinAt h d (Set.Ici 0) eStar)
    {e : ℝ} (he : 0 ≤ e) (hne : e ≠ eStar) :
    h e < h eStar + d * (e - eStar) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := hconc.lt_slope_of_hasDerivWithinAt he hes hlt hd
    rw [slope_def_field] at hs
    have := (lt_div_iff₀ (sub_pos.mpr hlt)).mp hs
    nlinarith
  · have hs := hconc.slope_lt_of_hasDerivWithinAt hes he hgt hd
    rw [slope_def_field] at hs
    have := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hs
    nlinarith

/-- A supporting tangent and the complementarity condition imply global optimality
of human capital per unit of child-rearing time. No assumed optimum is used. -/
theorem education_ratio_max_of_tangent {h : ℝ → ℝ} {τq τe eStar d : ℝ}
    (hq : 0 < τq) (ht : 0 ≤ τe) (hes : 0 ≤ eStar)
    (htangent : ∀ e, 0 ≤ e → h e ≤ h eStar + d * (e - eStar))
    (hfoc : EducationFOC τq τe eStar (h eStar) d) :
    ∀ e, 0 ≤ e → h e / childCost τq τe e ≤ h eStar / childCost τq τe eStar := by
  intro e he
  apply (div_le_div_iff₀ (childCost_pos hq ht he) (childCost_pos hq ht hes)).mpr
  have htan := mul_le_mul_of_nonneg_right (htangent e he) (childCost_pos hq ht hes).le
  have hsign := mul_nonpos_of_nonneg_of_nonpos he hfoc.1
  have hzero := hfoc.2
  unfold childCost at *
  nlinarith

/-- Strict concavity makes the education optimum unique whenever a finite point
satisfying equation (9) exists. This theorem does not assert existence. -/
theorem education_ratio_strict_of_concave {h : ℝ → ℝ} {τq τe eStar d : ℝ}
    (hq : 0 < τq) (ht : 0 ≤ τe) (hes : 0 ≤ eStar)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) h)
    (hd : HasDerivWithinAt h d (Set.Ici 0) eStar)
    (hfoc : EducationFOC τq τe eStar (h eStar) d)
    {e : ℝ} (he : 0 ≤ e) (hne : e ≠ eStar) :
    h e / childCost τq τe e < h eStar / childCost τq τe eStar := by
  apply (div_lt_div_iff₀ (childCost_pos hq ht he) (childCost_pos hq ht hes)).mpr
  have htan := mul_lt_mul_of_pos_right (strict_education_tangent hconc hes hd he hne)
    (childCost_pos hq ht hes)
  have hsign := mul_nonpos_of_nonneg_of_nonpos he hfoc.1
  have hzero := hfoc.2
  unfold childCost at *
  nlinarith

theorem education_ratio_max_of_concave {h : ℝ → ℝ} {τq τe eStar d : ℝ}
    (hq : 0 < τq) (ht : 0 ≤ τe) (hes : 0 ≤ eStar)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) h)
    (hd : HasDerivWithinAt h d (Set.Ici 0) eStar)
    (hfoc : EducationFOC τq τe eStar (h eStar) d) :
    ∀ e, 0 ≤ e → h e / childCost τq τe e ≤ h eStar / childCost τq τe eStar := by
  intro e he
  by_cases hh : e = eStar
  · subst e; exact le_rfl
  · exact (education_ratio_strict_of_concave hq ht hes hconc hd hfoc he hh).le

theorem education_ratio_unique {h : ℝ → ℝ} {τq τe eStar d e : ℝ}
    (hq : 0 < τq) (ht : 0 ≤ τe) (hes : 0 ≤ eStar)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) h)
    (hd : HasDerivWithinAt h d (Set.Ici 0) eStar)
    (hfoc : EducationFOC τq τe eStar (h eStar) d) (he : 0 ≤ e)
    (hmax : h eStar / childCost τq τe eStar ≤ h e / childCost τq τe e) : e = eStar := by
  by_contra hne
  exact (not_lt_of_ge hmax) (education_ratio_strict_of_concave hq ht hes hconc hd hfoc he hne)

/-- The original differential curvature restriction implies the concavity premise.
Continuity at zero is included; the strict second derivative is needed only inside. -/
theorem education_concave_of_second_derivative {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Ici 0))
    (hsecond : ∀ e, 0 < e → deriv (deriv h) e < 0) :
    StrictConcaveOn ℝ (Set.Ici 0) h := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ici 0) hc
  intro e he
  have he0 : 0 < e := by simpa using he
  exact hsecond e he0

/-- The original household problem, with the education optimality premise derived
from the original strict-concavity restriction and equation (9). -/
theorem household_optimal_of_education_foc {γ cMin z wNext τq τe eStar d : ℝ}
    {h : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (hw : 0 < wNext) (hq : 0 < τq) (he : 0 ≤ τe) (hestar : 0 ≤ eStar)
    (hh : ∀ e, 0 ≤ e → 0 < h e)
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) h)
    (hd : HasDerivWithinAt h d (Set.Ici 0) eStar)
    (hfoc : EducationFOC τq τe eStar (h eStar) d)
    {n e : ℝ} (hf : HouseholdFeasible z cMin τq τe n e) :
    householdUtility γ z wNext τq τe h n e ≤
      householdUtility γ z wNext τq τe h (fertility γ cMin z τq τe eStar) eStar :=
  household_optimal hγ0 hγ1 hc hz hw hq he hestar hh
    (education_ratio_max_of_concave hq he hestar hconc hd hfoc) hf

end MathEconLib.Examples.Macroeconomics.GalorWeil.Parent
