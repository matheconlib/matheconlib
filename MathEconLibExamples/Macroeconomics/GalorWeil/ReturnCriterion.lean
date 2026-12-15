/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Consumption
public import MathEconLibExamples.Macroeconomics.GalorWeil.IncomeResources
import Mathlib.Tactic.Linarith

/-!
# Which fertility levels put children back at subsistence?

Exact one-generation return criteria for the original GW accounting.
The parent state is dated t; its innovation, schooling and fertility choices
determine the state at t+1. No assertion that a return must occur is made.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- Resources needed for income y with the children's education and technology.
Every input is a parental observable or a parental choice. -/
def childIncomeResources (P : Model) (s : State) (y : ℝ) : ℝ :=
  incomeResources P {s with e := school P s, g := rate P s} y

/-- Parental fertility that places the children exactly at potential income y. -/
def returnFertilityCutoff (P : Model) (s : State) (y : ℝ) : ℝ :=
  (1 + rate P s) * s.x / childIncomeResources P s y

private lemma step_positive_coordinates {P : Model} {s : State}
    (hr : P.Regular) (hv : viable P s) :
    0 ≤ (step P s).e ∧ 0 ≤ (step P s).g ∧
    0 < (step P s).x ∧ 0 < (step P s).L := by
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have he : 0 ≤ school P s := hr.2.2.2.2.2.2.2.2.1 _ hg
  have hn := (positive hr hv).2.2.1
  exact ⟨he, hg, mul_pos (div_pos (by linarith) hn) hv.2.2.1,
    mul_pos hn hv.2.2.2.1⟩

/-- Higher parental fertility weakly lowers next-generation potential income,
with the children's education and technology evaluated at the parent state. -/
theorem child_income_le_iff {P : Model} {s : State} {y : ℝ}
    (hr : P.Regular) (hv : viable P s) (hy : 0 < y) :
    z P (step P s) ≤ y ↔ returnFertilityCutoff P s y ≤ births P s := by
  obtain ⟨he, hg, hx, _⟩ := step_positive_coordinates hr hv
  have hn := (positive hr hv).2.2.1
  have hX : 0 < childIncomeResources P s y := incomeResources_pos hr he hg hy
  have hi : z P (step P s) ≤ y ↔
      (step P s).x ≤ childIncomeResources P s y := by
    simpa only [not_lt, childIncomeResources, incomeResources, step] using
      not_congr (resources_lt_iff_income_lt hr he hg hx hy).symm
  rw [hi, returnFertilityCutoff, div_le_iff₀ hX]
  change (1 + rate P s) / births P s * s.x ≤ childIncomeResources P s y ↔ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  rw [mul_comm (childIncomeResources P s y)]

/-- The strict upper fertility bound is exactly next-generation viability in
income; the other viability coordinates follow from parental viability. -/
theorem child_income_gt_iff {P : Model} {s : State} {y : ℝ}
    (hr : P.Regular) (hv : viable P s) (hy : 0 < y) :
    y < z P (step P s) ↔ births P s < returnFertilityCutoff P s y := by
  simpa only [not_le] using not_congr (child_income_le_iff hr hv hy)

/-- Sharp return criterion. The fertility interval includes its lower endpoint
(binding subsistence at the frontier) and excludes its upper endpoint (zero
next-generation fertility at bare subsistence income). -/
theorem return_to_malthusian_iff {P : Model} {s : State}
    (hr : P.Regular) (hv : viable P s) :
    (viable P (step P s) ∧ (step P s).e = 0 ∧
      z P (step P s) ≤ frontier P) ↔
    school P s = 0 ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c := by
  have hc := hr.2.2.2.2.1
  have hF : 0 < frontier P := div_pos hc (sub_pos.mpr hr.2.2.2.1)
  obtain ⟨he, hg, hx, hL⟩ := step_positive_coordinates hr hv
  constructor
  · rintro ⟨hv',he',hz⟩
    exact ⟨he', (child_income_le_iff hr hv hF).mp hz,
      (child_income_gt_iff hr hv hc).mp hv'.2.2.2.2⟩
  · rintro ⟨he',hlo, hhi⟩
    exact ⟨⟨he, hg, hx, hL, (child_income_gt_iff hr hv hc).mpr hhi⟩,
      he',(child_income_le_iff hr hv hF).mpr hlo⟩

/-- On a viable state, the income frontier is exactly the binding consumption
constraint, including its boundary. -/
theorem consumption_at_floor_iff {P : Model} {s : State}
    (hr : P.Regular) (hv : viable P s) :
    consumption P s = P.c ↔ z P s ≤ frontier P := by
  rw [consumption_formula hr hv, max_eq_left_iff, frontier,
    le_div_iff₀ (sub_pos.mpr hr.2.2.2.1), mul_comm]

/-- The criterion also characterizes actual consumption at the floor, not
merely the potential-income label for the region. -/
theorem return_with_binding_consumption_iff {P : Model} {s : State}
    (hr : P.Regular) (hv : viable P s) :
    (viable P (step P s) ∧ (step P s).e = 0 ∧
      consumption P (step P s) = P.c) ↔
    school P s = 0 ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c := by
  rw [← return_to_malthusian_iff hr hv]
  constructor <;> rintro ⟨hv',he, hc⟩
  · exact ⟨hv',he, (consumption_at_floor_iff hr hv').mp hc⟩
  · exact ⟨hv',he, (consumption_at_floor_iff hr hv').mpr hc⟩

/-- Optional primitive trigger specialization. The exact schooling cutoff is
an explicit premise; regularity alone does not imply any such cutoff. -/
theorem return_to_malthusian_trigger_iff {P : Model} {s : State} {b : ℝ}
    (hr : P.Regular) (hv : viable P s)
    (htrigger : ∀ g, 0 ≤ g → (P.E g = 0 ↔ g ≤ b)) :
    (viable P (step P s) ∧ (step P s).e = 0 ∧
      z P (step P s) ≤ frontier P) ↔
    rate P s ≤ b ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c := by
  rw [return_to_malthusian_iff hr hv]
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  rw [school, htrigger _ hg]

/-- Precise timing at an arbitrary date. Only parental viability at t is
assumed; next-generation viability is part of the characterized event. -/
theorem return_at_date_iff {P : Model} {s : State} (t : ℕ)
    (hr : P.Regular) (hv : viable P (path P s t)) :
    (viable P (path P s (t + 1)) ∧ (path P s (t + 1)).e = 0 ∧
      z P (path P s (t + 1)) ≤ frontier P) ↔
    school P (path P s t) = 0 ∧
      returnFertilityCutoff P (path P s t) (frontier P) ≤ births P (path P s t) ∧
      births P (path P s t) < returnFertilityCutoff P (path P s t) P.c := by
  rw [path_step]
  exact return_to_malthusian_iff hr hv

end MathEconLibExamples.Macroeconomics.GalorWeil
end
