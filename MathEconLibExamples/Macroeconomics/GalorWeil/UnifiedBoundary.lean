/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookExample
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedHousehold
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The zero-growth boundary slice

Concavity and a finite zero right derivative are compatible with a weakly
increasing slice only when that slice is flat. Thus strictly increasing
human capital at g = 0 and a zero origin derivative cannot both be required.
Here strict shape restrictions apply for positive growth. The boundary slice
is considered separately, following Chapter 5, footnote 16.

The example has a positive marginal human-capital return at the origin, but
zero schooling still solves the global quantity-quality ratio problem because
education consumes parental time.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBoundary
open Set
open UnifiedBookExample

/-- One strictly higher value suffices; strict increase everywhere is stronger. -/
theorem positive_right_derivative {f : ℝ → ℝ} {d y : ℝ}
    (hc : ConcaveOn ℝ (Ici 0) f) (hd : HasDerivWithinAt f d (Ioi 0) 0)
    (hy : 0 < y) (hf : f 0 < f y) : 0 < d := by
  have hs := hc.slope_le_of_hasDerivWithinAt_Ioi (by simp) hy.le hy hd
  have hp : 0 < slope f 0 y := by
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hf) (by simpa using hy)
  exact hp.trans_le hs

theorem strictly_increasing_boundary {f : ℝ → ℝ} {d : ℝ}
    (hc : ConcaveOn ℝ (Ici 0) f) (hm : StrictMonoOn f (Ici 0))
    (hd : HasDerivWithinAt f d (Ioi 0) 0) : 0 < d :=
  positive_right_derivative hc hd (by norm_num : (0:ℝ) < 1)
    (hm (by simp) (by norm_num) (by norm_num))

/-- With weak monotonicity, a zero boundary derivative forces the entire slice flat. -/
theorem zero_right_derivative_flat {f : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ici 0) f) (hm : MonotoneOn f (Ici 0))
    (hd : HasDerivWithinAt f 0 (Ioi 0) 0) {e : ℝ} (he : 0 ≤ e) : f e = f 0 := by
  rcases he.eq_or_lt with he|he
  · rw [← he]
  have hs := hc.slope_le_of_hasDerivWithinAt_Ioi (by simp) he.le he hd
  rw [slope_def_field, sub_zero, div_le_iff₀ he, zero_mul] at hs
  exact le_antisymm (sub_nonpos.mp hs) (hm (by simp) he.le he.le)

theorem normalized_origin_derivative :
    HasDerivAt (fun e => model.h e 0) (1 / (2 * scale)) 0 := by
  have hh : HasDerivAt (fun e => Return.H e 0) (1 / 3) 0 := by
    simpa only [Parent.humanCapital, Return.H, Parent.humanCapitalE,
      add_zero, one_pow, mul_one] using
      Parent.humanCapital_deriv_e 1 (e := 0) (g := 0) le_rfl le_rfl
  have hd : HasDerivAt (fun e => Return.H (e / scale) 0)
      ((1 / 3) * (1 / scale)) 0 := by
    have ho : HasDerivAt (fun e => Return.H e 0) (1 / 3) (id (0:ℝ) / scale) := by
      simpa using hh
    convert ho.comp 0 ((hasDerivAt_id 0).div_const scale) using 1
    simp [Function.comp_def]
  convert hd.const_mul (3 / 2) using 1
  · rfl
  · ring

theorem normalized_origin_facts :
    model.h 0 0 = 1 ∧ 0 < 1 / (2 * scale) ∧ model.E 0 = 0 ∧ 0 < model.q := by
  have hscale := scale_pos
  refine ⟨human_origin, by positivity, ?_, ?_⟩
  · norm_num [model, Return.E]
  · norm_num [model, Historical.Inada.model, Historical.P]

/-- Zero schooling is a global ratio optimum despite a positive human-capital derivative. -/
theorem zero_schooling_demand :
    model.family.EducationDemand (fun e => model.h e 0) 0 := by
  have hscale := scale_pos
  refine ⟨le_rfl, ?_⟩
  intro e he
  have hv : 0 ≤ e / scale := div_nonneg he scale_pos.le
  have opt := Parent.schooling_global_optimum (g := 0) hv le_rfl
  have hs : Parent.schooling 0 = 0 := by norm_num [Parent.schooling]
  rw [hs] at opt
  have ident (a : ℝ) (ha : 0 ≤ a) :
      model.h a 0 / Parent.childCost model.family.q model.family.u a =
      (3 / (2 * scale)) * (Parent.humanCapital 1 (a / scale) 0 / (1 + a / scale)) := by
    have hden : 1 + a / scale ≠ 0 := ne_of_gt (by positivity)
    have hcost : scale + a ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg scale_pos ha)
    change (3 / 2) * Return.H (a / scale) 0 / (scale + 1 * a) = _
    dsimp [Return.H, Parent.humanCapital]
    field_simp [scale]
  rw [ident e he, ident 0 le_rfl]
  simpa only [zero_div, add_zero, div_one] using
    mul_le_mul_of_nonneg_left opt (by positivity : 0 ≤ 3 / (2 * scale))

/-- The full log-household optimum at zero technological growth and viable income. -/
theorem zero_schooling_log_choice {z : ℝ} (hz : model.c < z) :
    LogFamily.Choice model.family z 1 (fun e => model.h e 0)
      (model.family.fertility z 0) 0 := by
  have hF : model.family.Admissible := by
    norm_num [Family.Admissible, Model.family, model, Historical.Inada.model, Historical.P]
  have hh : ∀ e, 0 ≤ e → 0 < model.h e 0 :=
    fun e he => regular.2.2.2.2.2.2.2.1 e 0 he le_rfl
  apply (LogFamily.choice_iff hF hz hh).mpr
  refine ⟨?_, rfl⟩
  rw [show LogFamily.transformed (fun e => model.h e 0) 1 =
    (fun e => model.h e 0) by funext e; simp [LogFamily.transformed]]
  exact zero_schooling_demand

end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBoundary
end
