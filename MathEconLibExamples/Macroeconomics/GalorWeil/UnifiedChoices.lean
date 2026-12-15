/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookExample
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedHousehold
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedMoav
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From parental optimization to demographic paths

The normalized historical example supplies the global optimum at every date.
For the two-type economy the user supplies a schooling policy for each type
and verifies its one-dimensional ratio problem. Fertility and the comparison
of schooling choices then follow from the same household theorem.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, *Quarterly Journal of Economics* **117**(4), 1133–1191.
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil
namespace UnifiedBookExample

theorem ratio (g : ℝ) (hg : 0 ≤ g) :
    model.family.EducationDemand (fun e => model.h e g) (model.E g) := by
  have he : 0 ≤ model.E g := mul_nonneg scale_pos.le (Return.education_bounded hg).1
  refine ⟨he, ?_⟩
  intro x hx
  have hi : ∀ e : ℝ, 0 ≤ e →
      model.h e g / Parent.childCost model.family.q model.family.u e =
      ((3 / 2) / scale) * (Return.H (e / scale) g / (1 + e / scale)) := by
    intro e he'
    change ((3 / 2) * Return.H (e / scale) g) / (scale + 1 * e) = _
    have hs := scale_pos
    rw [one_mul, show scale + e = scale * (1 + e / scale) by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne']]
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hi x hx, hi _ he]
  change _ ≤ _ * (Return.H (scale * Return.E g / scale) g / (1 + scale * Return.E g / scale))
  rw [mul_div_cancel_left₀ _ scale_pos.ne']
  exact mul_le_mul_of_nonneg_left
    (Parent.schooling_global_optimum (div_nonneg hx scale_pos.le) hg)
    (div_nonneg (by norm_num) scale_pos.le)

/-- Every realized pair of choices maximizes the original log objective. -/
theorem optimal_history (t : ℕ) :
    LogFamily.Choice model.family (z model (history t)) 1
      (fun e => model.h e (rate model (history t))) (births model (history t))
      (school model (history t)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hi⟩ := regular
  have hv := all_viable t
  exact LogFamily.book_optimum regular rfl hv (ratio _ (hi _ _ hv.1 hv.2.2.2.1))

end UnifiedBookExample

namespace UnifiedMoav.Model

def household (P : Model) : Family := ⟨P.γ, P.c, P.δ, 1⟩
def nextHuman (P : Model) (s : State) (e : ℝ) := P.h e (P.growth s.g s.q)

theorem optimal_types (P : Model) (s : State) (βa βb : ℝ)
    (hF : P.household.Admissible) (hv : P.Viable s)
    (hh : ∀ e, 0 ≤ e → 0 < P.nextHuman s e)
    (ha : P.household.EducationDemand (LogFamily.transformed (P.nextHuman s) βa)
      (P.eA (P.growth s.g s.q)))
    (hb : P.household.EducationDemand (LogFamily.transformed (P.nextHuman s) βb)
      (P.eB (P.growth s.g s.q))) :
    LogFamily.Choice P.household (P.incomeA s) βa (P.nextHuman s)
      (P.birthsA s) (P.eA (P.growth s.g s.q)) ∧
    LogFamily.Choice P.household (P.incomeB s) βb (P.nextHuman s)
      (P.birthsB s) (P.eB (P.growth s.g s.q)) := by
  refine ⟨(LogFamily.choice_iff hF hv.2.2.1 hh).mpr ⟨ha, ?_⟩,
    (LogFamily.choice_iff hF hv.2.2.2.1 hh).mpr ⟨hb, ?_⟩⟩ <;>
    simp [birthsA, birthsB, fertility, childTime, Family.fertility,
      Parent.fertility, Parent.childTime, Parent.childCost, household]

theorem sorted_types (P : Model) (s : State) {βa βb : ℝ}
    (hF : P.household.Admissible) (hv : P.Viable s) (hβ : βb < βa)
    (hh : ∀ e, 0 ≤ e → 0 < P.nextHuman s e)
    (hinc : StrictMonoOn (P.nextHuman s) (Set.Ici 0))
    (ha : P.household.EducationDemand (LogFamily.transformed (P.nextHuman s) βa)
      (P.eA (P.growth s.g s.q)))
    (hb : P.household.EducationDemand (LogFamily.transformed (P.nextHuman s) βb)
      (P.eB (P.growth s.g s.q))) :
    P.eB (P.growth s.g s.q) ≤ P.eA (P.growth s.g s.q) := by
  obtain ⟨ca, cb⟩ := P.optimal_types s βa βb hF hv hh ha hb
  exact LogFamily.quality_sort hF hv.2.2.1 hv.2.2.2.1 hβ hh hinc ca cb

end UnifiedMoav.Model
end MathEconLibExamples.Macroeconomics.GalorWeil
