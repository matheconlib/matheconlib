/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnEpoch
public import MathEconLibExamples.Macroeconomics.GalorWeil.Regeneration
import Mathlib.Tactic.Linarith

/-!
# Environmental pressure and the exact household income threshold

The parental model determines growth, schooling and fertility. Environmental
services then multiply next-generation effective resources by their stock
ratio. The pressure budget is an exact household-income cutoff, including
complete exhaustion of environmental services. A separate next-generation
innovation function may govern the grandchildren's schooling choice.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

def resourceStep (P : Model) (s : State) (r R D : ℝ) : State :=
  {step P s with x := (step P s).x * stockNext r R D / R}

def budget (P : Model) (s : State) (r R y : ℝ) :=
  R + renewal r R - childIncomeResources P s y * R / (step P s).x

private theorem next_coordinates {P : Model} {s : State}
    (hr : P.Regular) (hv : viable P s) :
    0 ≤ school P s ∧ 0 ≤ rate P s ∧ 0 < (step P s).x ∧ 0 < (step P s).L := by
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have he : 0 ≤ school P s := hr.2.2.2.2.2.2.2.2.1 _ hg
  have hn := (positive hr hv).2.2.1
  exact ⟨he, hg, mul_pos (div_pos (by linarith) hn) hv.2.2.1,
    mul_pos hn hv.2.2.2.1⟩

/-- The pressure inequality remains exact when environmental services vanish. -/
theorem income_gt_iff {P : Model} {s : State} {r R D y : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) (hy : 0 < y) :
    y < z P (resourceStep P s r R D) ↔ D < budget P s r R y := by
  obtain ⟨he, hg, hx, _⟩ := next_coordinates hr hv
  have hX : 0 < childIncomeResources P s y := incomeResources_pos hr he hg hy
  have hthreshold : 0 < childIncomeResources P s y * R / (step P s).x :=
    div_pos (mul_pos hX hR) hx
  have hstock := stockNext_nonneg r R D
  by_cases hpos : 0 < stockNext r R D
  · have hresource : 0 < (resourceStep P s r R D).x := div_pos (mul_pos hx hpos) hR
    have hincome := resources_lt_iff_income_lt (s := resourceStep P s r R D)
      hr he hg hresource hy
    have hresources : incomeResources P (resourceStep P s r R D) y =
        childIncomeResources P s y := rfl
    rw [← hincome, hresources]
    change childIncomeResources P s y < (step P s).x * stockNext r R D / R ↔ _
    rw [lt_div_iff₀ hR, mul_comm ((step P s).x) (stockNext r R D), ← div_lt_iff₀ hx]
    unfold stockNext budget
    rw [lt_max_iff]
    constructor
    · rintro (hbad | hgood)
      · exact (hthreshold.not_gt hbad).elim
      · linarith
    · intro hgood
      exact Or.inr (by linarith)
  · have hzero : stockNext r R D = 0 := le_antisymm (le_of_not_gt hpos) hstock
    have hraw : R + renewal r R - D ≤ 0 := by
      exact (le_max_right 0 _).trans (le_of_eq hzero)
    have hz : z P (resourceStep P s r R D) = 0 := by
      simp only [z, resourceStep, hzero, mul_zero, zero_div]
      rw [Real.zero_rpow (by linarith [hr.2.1] : 1 - P.α ≠ 0), mul_zero]
    rw [hz]
    unfold budget
    constructor <;> intro hbad <;> linarith

theorem income_le_iff {P : Model} {s : State} {r R D y : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) (hy : 0 < y) :
    z P (resourceStep P s r R D) ≤ y ↔ budget P s r R y ≤ D := by
  simpa only [not_lt] using not_congr (income_gt_iff hr hv hR hy)

theorem viable_iff {P : Model} {s : State} {r R D : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) :
    viable P (resourceStep P s r R D) ↔ D < budget P s r R P.c := by
  have hc := hr.2.2.2.2.1
  constructor
  · intro v
    exact (income_gt_iff hr hv hR hc).mp v.2.2.2.2
  · intro hD
    obtain ⟨he, hg, hx, hL⟩ := next_coordinates hr hv
    have hincome := (income_gt_iff hr hv hR hc).mpr hD
    have hstock : 0 < stockNext r R D := by
      have hX : 0 < childIncomeResources P s P.c := incomeResources_pos hr he hg hc
      have hthreshold : 0 < childIncomeResources P s P.c * R / (step P s).x :=
        div_pos (mul_pos hX hR) hx
      apply lt_of_lt_of_le _ (le_max_right _ _)
      unfold budget at hD
      linarith
    exact ⟨he, hg, div_pos (mul_pos hx hstock) hR, hL, hincome⟩

theorem floor_iff {P : Model} {s : State} {r R D : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) :
    (viable P (resourceStep P s r R D) ∧
      consumption P (resourceStep P s r R D) = P.c) ↔
    budget P s r R (frontier P) ≤ D ∧ D < budget P s r R P.c := by
  have hF : 0 < frontier P := div_pos hr.2.2.2.2.1 (sub_pos.mpr hr.2.2.2.1)
  constructor
  · rintro ⟨v, hfloor⟩
    exact ⟨(income_le_iff hr hv hR hF).mp ((consumption_at_floor_iff hr v).mp hfloor),
      (viable_iff hr hv hR).mp v⟩
  · rintro ⟨hlo, hhi⟩
    have v := (viable_iff hr hv hR).mpr hhi
    exact ⟨v, (consumption_at_floor_iff hr v).mpr ((income_le_iff hr hv hR hF).mpr hlo)⟩

/-- Parental choices use `P`, while the new innovation function `f` determines
whether the resulting adults educate their own children. -/
theorem corner_with_innovation_iff {P : Model} {s : State} {r R D : ℝ}
    {f : ℝ → ℝ → ℝ} (hr : P.Regular) (hv : viable P s) (hR : 0 < R)
    (hq : ({ P with innov := f } : Model).Regular) :
    AtMalthusianCorner {P with innov := f} (resourceStep P s r R D) ↔
    school P s = 0 ∧ budget P s r R (frontier P) ≤ D ∧
      D < budget P s r R P.c ∧ P.E (f 0 (births P s * s.L)) = 0 := by
  have hF : 0 < frontier P := div_pos hr.2.2.2.2.1 (sub_pos.mpr hr.2.2.2.1)
  constructor
  · rintro ⟨v, he, hfloor, hs⟩
    have hlo := (consumption_at_floor_iff hq v).mp hfloor
    have lo := (income_le_iff hr hv hR hF).mp hlo
    have hi := (viable_iff hr hv hR).mp v
    change school P s = 0 at he
    change P.E (f (school P s) (births P s * s.L)) = 0 at hs
    rw [he] at hs
    exact ⟨he, lo, hi, hs⟩
  · rintro ⟨he, hlo, hhi, hs⟩
    have v := (viable_iff hr hv hR).mpr hhi
    refine ⟨v, he, ?_, ?_⟩
    · exact (consumption_at_floor_iff hq v).mpr ((income_le_iff hr hv hR hF).mpr hlo)
    · change P.E (f (school P s) (births P s * s.L)) = 0
      rwa [he]

theorem corner_iff {P : Model} {s : State} {r R D : ℝ}
    (hr : P.Regular) (hv : viable P s) (hR : 0 < R) :
    AtMalthusianCorner P (resourceStep P s r R D) ↔
    school P s = 0 ∧ budget P s r R (frontier P) ≤ D ∧
      D < budget P s r R P.c ∧ P.E (P.innov 0 (births P s * s.L)) = 0 :=
  corner_with_innovation_iff hr hv hR hr

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
end
