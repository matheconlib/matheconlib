/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Fertility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Galor–Weil household problem

The household block of Galor and Weil (2000), equations (4)–(10), treats subsistence
as a lower bound on consumption. The next-period wage and technological state are
fixed. The results establish optimality conditional on education demand, unique
conditional fertility, and the boundary and infeasibility cases. Population and
technology dynamics are outside this module.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil.Parent

noncomputable def childCost (τq τe e : ℝ) : ℝ := τq + τe * e
noncomputable def fertility (γ cMin z τq τe e : ℝ) : ℝ :=
  childTime γ cMin z / childCost τq τe e

def HouseholdFeasible (z cMin τq τe n e : ℝ) : Prop :=
  0 ≤ n ∧ 0 ≤ e ∧ cMin ≤ z * (1 - n * childCost τq τe e)

noncomputable def householdUtility (γ z wNext τq τe : ℝ) (h : ℝ → ℝ)
    (n e : ℝ) : ℝ :=
  (z * (1 - n * childCost τq τe e)) ^ (1 - γ) * (wNext * n * h e) ^ γ

lemma childCost_pos {τq τe e : ℝ} (hq : 0 < τq) (he : 0 ≤ τe) (hx : 0 ≤ e) :
    0 < childCost τq τe e := by
  unfold childCost
  positivity

/-- At a specified schooling level only the total time cost per child matters
for the feasible set. The wage and human capital enter as value per child. -/
noncomputable def quantityProblem (γ cMin τq τe e : ℝ) : Fertility :=
  ⟨γ, cMin, childCost τq τe e⟩

/-- Fixed schooling identifies household feasibility with the quantity problem
and nonnegative education, independently of the preference weight. -/
theorem feasible_at_education (γ cMin z τq τe n e : ℝ) :
    HouseholdFeasible z cMin τq τe n e ↔
      0 ≤ e ∧ (quantityProblem γ cMin τq τe e).Feasible z n := by
  simp only [HouseholdFeasible, Fertility.Feasible, quantityProblem]
  exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

lemma feasible_time_le {z cMin τq τe n e : ℝ} (hz : 0 < z)
    (hf : HouseholdFeasible z cMin τq τe n e) :
    n * childCost τq τe e ≤ 1 - cMin / z := by
  exact Fertility.feasible_time_le hz ((feasible_at_education 0 cMin z τq τe n e).mp hf).2

lemma chosen_feasible {γ cMin z τq τe e : ℝ}
    (hγ : 0 < γ) (hc : 0 < cMin) (hz : cMin < z)
    (hq : 0 < τq) (he : 0 ≤ τe) (hx : 0 ≤ e) :
    HouseholdFeasible z cMin τq τe (fertility γ cMin z τq τe e) e := by
  have hk := childCost_pos hq he hx
  have hs := childTime_pos hγ hc hz
  refine ⟨(div_pos hs hk).le, hx, ?_⟩
  unfold fertility
  rw [div_mul_cancel₀ _ hk.ne']
  have hm : childTime γ cMin z ≤ 1 - cMin / z := min_le_right _ _
  have hd : cMin / z ≤ 1 - childTime γ cMin z := by linarith
  simpa [mul_comm] using (div_le_iff₀ (hc.trans hz)).mp hd

theorem utility_at_education (γ cMin z wNext τq τe : ℝ) (h : ℝ → ℝ) (n e : ℝ) :
    householdUtility γ z wNext τq τe h n e =
      (quantityProblem γ cMin τq τe e).utility z (wNext * h e) n := by
  unfold householdUtility Fertility.utility quantityProblem
  rw [show wNext * n * h e = wNext * h e * n by ring]

/-- Original Cobb--Douglas household utility is maximized by the separated policies.
The education premise is discharged from concavity and equation (9) in `School`. -/
theorem household_optimal {γ cMin z wNext τq τe eStar : ℝ} {h : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (hw : 0 < wNext) (hq : 0 < τq) (he : 0 ≤ τe) (hestar : 0 ≤ eStar)
    (hh : ∀ e, 0 ≤ e → 0 < h e)
    (heduc : ∀ e, 0 ≤ e → h e / childCost τq τe e ≤ h eStar / childCost τq τe eStar)
    {n e : ℝ} (hf : HouseholdFeasible z cMin τq τe n e) :
    householdUtility γ z wNext τq τe h n e ≤
      householdUtility γ z wNext τq τe h (fertility γ cMin z τq τe eStar) eStar := by
  have hk := childCost_pos hq he hf.2.1
  have hks := childCost_pos hq he hestar
  let F := quantityProblem γ cMin τq τe eStar
  let m := n * childCost τq τe e / childCost τq τe eStar
  have hreg : F.Regular := ⟨hγ0, hγ1, hc, hks⟩
  have hopt : F.IsChoice z (wNext * h eStar) (fertility γ cMin z τq τe eStar) :=
    (Fertility.isChoice_iff hreg (hc.trans hz) (mul_pos hw (hh eStar hestar))).mpr
      ⟨hz.le, rfl⟩
  have hm : m * F.k = n * childCost τq τe e := div_mul_cancel₀ _ hks.ne'
  have hv : F.Feasible z m :=
    ⟨div_nonneg (mul_nonneg hf.1 hk.le) hks.le, by rw [hm]; exact hf.2.2⟩
  have hvalue : wNext * n * h e ≤ wNext * h eStar * m := by
    calc
      _ = wNext * (n * childCost τq τe e) * (h e / childCost τq τe e) := by field_simp
      _ ≤ wNext * (n * childCost τq τe e) * (h eStar / childCost τq τe eStar) :=
        mul_le_mul_of_nonneg_left (heduc e hf.2.1) (mul_nonneg hw.le (mul_nonneg hf.1 hk.le))
      _ = _ := by unfold m; ring
  rw [utility_at_education γ cMin z wNext τq τe h _ eStar]
  refine le_trans ?_ (hopt.2 m hv)
  unfold householdUtility Fertility.utility
  rw [hm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg (mul_nonneg hw.le hf.1) (hh _ hf.2.1).le) hvalue hγ0.le)
    (Real.rpow_nonneg (hc.le.trans hf.2.2) _)

/-- Every maximizing feasible choice has exactly the time allocation in equation (8).
It is enough that changing fertility at the same education cannot improve utility. -/
theorem household_time_unique {γ cMin z wNext τq τe n e : ℝ} {h : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (hw : 0 < wNext) (hq : 0 < τq) (he : 0 ≤ τe) (hh : 0 < h e)
    (hf : HouseholdFeasible z cMin τq τe n e)
    (hmax : householdUtility γ z wNext τq τe h (fertility γ cMin z τq τe e) e ≤
      householdUtility γ z wNext τq τe h n e) :
    n * childCost τq τe e = childTime γ cMin z := by
  let F := quantityProblem γ cMin τq τe e
  have hk := childCost_pos hq he hf.2.1
  have hr : F.Regular := ⟨hγ0, hγ1, hc, hk⟩
  have hv : F.Feasible z n := ((feasible_at_education γ cMin z τq τe n e).mp hf).2
  change n * F.k = childTime γ cMin z
  apply (eq_div_iff hk.ne').mp
  by_contra hne
  rw [utility_at_education γ cMin, utility_at_education γ cMin] at hmax
  exact (Fertility.strict_optimal hr hz (mul_pos hw hh) hv hne).not_ge hmax

/-- Equation (10): fertility is uniquely fixed once optimal education is fixed. -/
theorem household_fertility_unique {γ cMin z wNext τq τe n e : ℝ} {h : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < cMin) (hz : cMin < z)
    (hw : 0 < wNext) (hq : 0 < τq) (he : 0 ≤ τe) (hh : 0 < h e)
    (hf : HouseholdFeasible z cMin τq τe n e)
    (hmax : householdUtility γ z wNext τq τe h (fertility γ cMin z τq τe e) e ≤
      householdUtility γ z wNext τq τe h n e) : n = fertility γ cMin z τq τe e := by
  unfold fertility
  apply (eq_div_iff (childCost_pos hq he hf.2.1).ne').mpr
  exact household_time_unique hγ0 hγ1 hc hz hw hq he hh hf hmax

/-- At the viability boundary every feasible household has zero fertility. Education
is then unidentified. The optimal number of children remains uniquely determined. -/
theorem boundary_fertility_zero {cMin τq τe n e : ℝ}
    (hc : 0 < cMin) (hq : 0 < τq) (he : 0 ≤ τe)
    (hf : HouseholdFeasible cMin cMin τq τe n e) : n = 0 := by
  have hv := (feasible_at_education 0 cMin cMin τq τe n e).mp hf
  exact Fertility.boundary_feasible_zero hc (childCost_pos hq he hv.1) hv.2

/-- At the exact subsistence boundary every feasible original-utility value is zero. -/
theorem boundary_utility_zero {γ cMin wNext τq τe n e : ℝ} {h : ℝ → ℝ}
    (hγ : 0 < γ) (hc : 0 < cMin) (hq : 0 < τq) (he : 0 ≤ τe)
    (hf : HouseholdFeasible cMin cMin τq τe n e) :
    householdUtility γ cMin wNext τq τe h n e = 0 := by
  rw [boundary_fertility_zero hc hq he hf]
  simp [householdUtility, Real.zero_rpow hγ.ne']

/-- Below subsistence no nonnegative fertility/education choice is feasible. -/
theorem infeasible_below_subsistence {z cMin τq τe n e : ℝ}
    (hz0 : 0 < z) (hz : z < cMin) (hq : 0 < τq) (he : 0 ≤ τe) :
    ¬ HouseholdFeasible z cMin τq τe n e := by
  intro hf
  have hv := (feasible_at_education 0 cMin z τq τe n e).mp hf
  exact hz.not_ge (Fertility.feasible_income (childCost_pos hq he hv.1).le hz0 hv.2)

end MathEconLib.Examples.Macroeconomics.GalorWeil.Parent
