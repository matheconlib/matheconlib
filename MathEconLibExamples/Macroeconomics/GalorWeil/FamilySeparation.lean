/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Family

import Mathlib.Tactic.Ring

/-!
# Separating fertility and education choices

Above subsistence, quantity and education separate in both directions in the
household block of Galor and Weil (2000), equations (4)–(10). The equivalences
assume positive wages and positive human capital on feasible education levels.
Education need not be unique, differentiable, or strictly concave. The results
characterize choices without asserting existence of education demand or
introducing population and technology dynamics.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From
Malthusian Stagnation to the Demographic Transition and Beyond*,
*American Economic Review* **90**(4), 806–828, equations (4)–(10).
[DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.GalorWeil
namespace Family

/-- A global family choice is exactly a ratio-maximizing education paired with
its conditional fertility. Income and wage do not enter the education problem. -/
theorem choice_iff {F : Family} (hF : F.Admissible) {z w n e : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w)
    (hh : ∀ e, 0 ≤ e → 0 < h e) :
    F.IsChoice z w h n e ↔ F.EducationDemand h e ∧ n = F.fertility z e := by
  constructor
  · intro hc
    have he := hc.1.2.1
    have hn := quantity_of_choice hF hz hw (hh e he) hc
    refine ⟨⟨he, ?_⟩, hn⟩
    intro x hx
    let s := Parent.childTime F.γ F.c z
    have hs : 0 < s := Parent.childTime_pos hF.1 hF.2.2.1 hz
    have hs1 : s < 1 := Parent.childTime_lt_one hF.2.1
    have hws : 0 < w * s := mul_pos hw hs
    have hcons : 0 < (z * (1 - s)) ^ (1 - F.γ) :=
      Real.rpow_pos_of_pos (mul_pos (hF.2.2.1.trans hz) (sub_pos.mpr hs1)) _
    have hu : ∀ y, 0 ≤ y → F.utility z w h (F.fertility z y) y =
        (z * (1 - s)) ^ (1 - F.γ) *
          (w * s * (h y / Parent.childCost F.q F.u y)) ^ F.γ := by
      intro y hy
      have hk := Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 hy
      unfold utility Parent.householdUtility fertility Parent.fertility
      rw [div_mul_cancel₀ _ hk.ne']
      congr 2
      dsimp [s]
      ring
    have hm := hc.2 _ _ (fertility_feasible hF hz hx)
    rw [hn, hu x hx, hu e he] at hm
    have hb := (mul_le_mul_iff_right₀ hcons).mp hm
    have hkx := Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 hx
    have hke := Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he
    have hr := (Real.rpow_le_rpow_iff
      (mul_pos hws (div_pos (hh x hx) hkx)).le
      (mul_pos hws (div_pos (hh e he) hke)).le hF.1).mp hb
    exact (mul_le_mul_iff_right₀ hws).mp hr
  · rintro ⟨hd, rfl⟩
    exact choice_of_ratio hF hz hw hh hd

/-- The standalone optimizer at any given schooling level. -/
noncomputable def childProblem (F : Family) (e : ℝ) : Fertility :=
  Parent.quantityProblem F.γ F.c F.q F.u e

theorem childProblem_regular {F : Family} (hF : F.Admissible) {e : ℝ} (he : 0 ≤ e) :
    (F.childProblem e).Regular :=
  ⟨hF.1, hF.2.1, hF.2.2.1, Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he⟩

/-- Joint optimization is equivalent to solving two independent problems in order.
The second problem takes the time cost and the value of a child from the first. -/
theorem separate_choices_iff {F : Family} (hF : F.Admissible) {z w n e : ℝ}
    {h : ℝ → ℝ} (hz : F.c < z) (hw : 0 < w) (hh : ∀ a, 0 ≤ a → 0 < h a) :
    F.IsChoice z w h n e ↔ F.EducationDemand h e ∧
      (F.childProblem e).IsChoice z (w * h e) n := by
  rw [choice_iff hF hz hw hh]
  constructor
  · rintro ⟨hd, hn⟩
    exact ⟨hd, (Fertility.isChoice_iff (childProblem_regular hF hd.1)
      (hF.2.2.1.trans hz) (mul_pos hw (hh e hd.1))).mpr ⟨hz.le, hn⟩⟩
  · rintro ⟨hd, hc⟩
    exact ⟨hd, ((Fertility.isChoice_iff (childProblem_regular hF hd.1)
      (hF.2.2.1.trans hz) (mul_pos hw (hh e hd.1))).mp hc).2⟩

end Family
end MathEconLib.Examples.Macroeconomics.GalorWeil
