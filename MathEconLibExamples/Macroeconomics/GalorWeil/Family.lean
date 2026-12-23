/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Household
public import MathEconLibExamples.Macroeconomics.GalorWeil.School

import Mathlib.Tactic.Linarith

/-!
# A price-taking Galor–Weil family

This family API packages the household block in Galor and Weil (2000), equations
(4)–(10). Income and the next-period wage are external parameters. Education
demand maximizes human capital per unit of child-rearing time; quantity then
follows from the budget. Comparative statics hold education fixed unless stated
otherwise. The family is independent of population and technology dynamics;
existence of education demand is supplied separately for each technology.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil

structure Family where
  γ : ℝ
  c : ℝ
  q : ℝ
  u : ℝ

namespace Family

noncomputable def fertility (F : Family) (z e : ℝ) : ℝ :=
  Parent.fertility F.γ F.c z F.q F.u e

/-- Primitive restrictions; income viability and wage positivity are stated separately. -/
def Admissible (F : Family) : Prop :=
  0 < F.γ ∧ F.γ < 1 ∧ 0 < F.c ∧ 0 < F.q ∧ 0 ≤ F.u

def Feasible (F : Family) (z n e : ℝ) : Prop :=
  Parent.HouseholdFeasible z F.c F.q F.u n e

noncomputable def utility (F : Family) (z w : ℝ) (h : ℝ → ℝ) (n e : ℝ) : ℝ :=
  Parent.householdUtility F.γ z w F.q F.u h n e

/-- Education demand is independent of income and next-period wage. This predicate
states the ratio problem; existence is supplied separately for each technology. -/
def EducationDemand (F : Family) (h : ℝ → ℝ) (eStar : ℝ) : Prop :=
  0 ≤ eStar ∧ ∀ e, 0 ≤ e →
    h e / Parent.childCost F.q F.u e ≤ h eStar / Parent.childCost F.q F.u eStar

/-- A global choice in the original Cobb--Douglas utility, including subsistence. -/
def IsChoice (F : Family) (z w : ℝ) (h : ℝ → ℝ) (nStar eStar : ℝ) : Prop :=
  F.Feasible z nStar eStar ∧ ∀ n e, F.Feasible z n e →
    F.utility z w h n e ≤ F.utility z w h nStar eStar

theorem fertility_feasible {F : Family} (hF : F.Admissible) {z e : ℝ}
    (hz : F.c < z) (he : 0 ≤ e) : F.Feasible z (F.fertility z e) e :=
  Parent.chosen_feasible hF.1 hF.2.2.1 hz hF.2.2.2.1 hF.2.2.2.2 he

/-- Separating quantity and quality gives a global optimum, for every positive wage. -/
theorem choice_of_ratio {F : Family} (hF : F.Admissible) {z w eStar : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w)
    (hh : ∀ e, 0 ≤ e → 0 < h e) (hd : F.EducationDemand h eStar) :
    F.IsChoice z w h (F.fertility z eStar) eStar := by
  refine ⟨fertility_feasible hF hz hd.1, ?_⟩
  intro n e hf
  exact Parent.household_optimal hF.1 hF.2.1 hF.2.2.1 hz hw
    hF.2.2.2.1 hF.2.2.2.2 hd.1 hh hd.2 hf

/-- A global supporting tangent and a boundary-aware FOC suffice. Strict concavity
is not needed for existence of this optimum or for this sufficiency result. -/
theorem educationDemand_of_foc {F : Family} (hF : F.Admissible)
    {h : ℝ → ℝ} {eStar d : ℝ} (he : 0 ≤ eStar)
    (htangent : ∀ e, 0 ≤ e → h e ≤ h eStar + d * (e - eStar))
    (hfoc : Parent.EducationFOC F.q F.u eStar (h eStar) d) :
    F.EducationDemand h eStar :=
  ⟨he, Parent.education_ratio_max_of_tangent hF.2.2.2.1 hF.2.2.2.2 he htangent hfoc⟩

theorem choice_of_foc {F : Family} (hF : F.Admissible) {z w eStar d : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w)
    (hh : ∀ e, 0 ≤ e → 0 < h e) (he : 0 ≤ eStar)
    (htangent : ∀ e, 0 ≤ e → h e ≤ h eStar + d * (e - eStar))
    (hfoc : Parent.EducationFOC F.q F.u eStar (h eStar) d) :
    F.IsChoice z w h (F.fertility z eStar) eStar :=
  choice_of_ratio hF hz hw hh (educationDemand_of_foc hF he htangent hfoc)

/-- Every global optimum has the displayed quantity conditional on its education. -/
theorem quantity_of_choice {F : Family} (hF : F.Admissible) {z w n e : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w) (hh : 0 < h e)
    (hchoice : F.IsChoice z w h n e) : n = F.fertility z e := by
  exact Parent.household_fertility_unique hF.1 hF.2.1 hF.2.2.1 hz hw
    hF.2.2.2.1 hF.2.2.2.2 hh hchoice.1
    (hchoice.2 _ _ (fertility_feasible hF hz hchoice.1.2.1))

/-- Income raises quantity weakly, at fixed education; saturation is permitted. -/
theorem fertility_mono_income {F : Family} (hF : F.Admissible) {z₁ z₂ e : ℝ}
    (hz : F.c < z₁) (hzz : z₁ ≤ z₂) (he : 0 ≤ e) :
    F.fertility z₁ e ≤ F.fertility z₂ e := by
  have hdiv := div_le_div_of_nonneg_left hF.2.2.1.le (hF.2.2.1.trans hz) hzz
  apply div_le_div_of_nonneg_right _ (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he).le
  exact min_le_min_left _ (by linarith : 1 - F.c / z₁ ≤ 1 - F.c / z₂)

/-- Higher chosen education lowers quantity weakly, holding income and prices fixed. -/
theorem fertility_antitone_education {F : Family} (hF : F.Admissible) {z e₁ e₂ : ℝ}
    (hz : F.c < z) (he : 0 ≤ e₁) (hee : e₁ ≤ e₂) :
    F.fertility z e₂ ≤ F.fertility z e₁ := by
  apply div_le_div_of_nonneg_left (Parent.childTime_pos hF.1 hF.2.2.1 hz).le
    (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he)
  unfold Parent.childCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hee hF.2.2.2.2)

/-- A higher unit education cost lowers quantity at fixed education. This is a
conditional comparative static, not a sign claim after education readjusts. -/
theorem fertility_antitone_quality_price {F : Family} (hF : F.Admissible)
    {z e u' : ℝ} (hz : F.c < z) (he : 0 ≤ e) (hu : F.u ≤ u') :
    ({ F with u := u' } : Family).fertility z e ≤ F.fertility z e := by
  apply div_le_div_of_nonneg_left (Parent.childTime_pos hF.1 hF.2.2.1 hz).le
    (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu he)

/-- A higher base child-rearing cost also lowers quantity at fixed education. -/
theorem fertility_antitone_base_price {F : Family} (hF : F.Admissible)
    {z e q' : ℝ} (hz : F.c < z) (he : 0 ≤ e) (hq : F.q ≤ q') :
    ({ F with q := q' } : Family).fertility z e ≤ F.fertility z e := by
  apply div_le_div_of_nonneg_left (Parent.childTime_pos hF.1 hF.2.2.1 hz).le
    (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he)
  exact add_le_add hq le_rfl

/-- Once the unconstrained time share is affordable, further income leaves quantity
unchanged at fixed education. -/
theorem fertility_of_unconstrained {F : Family} {z e : ℝ}
    (hz : F.γ ≤ 1 - F.c / z) :
    F.fertility z e = F.γ / Parent.childCost F.q F.u e := by
  simp only [fertility, Parent.fertility, Parent.childTime, min_eq_left hz]

end Family
end MathEconLib.Examples.Macroeconomics.GalorWeil
