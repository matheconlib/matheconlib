/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedChoices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A separate example with a flat zero-growth human-capital slice

The human-capital technology is capped at one away from zero growth, and is
identically one at zero growth. The cap does not affect the chosen schooling
levels or any date of the historical trajectory, including its initial date.
The global household optimum is preserved by lowering only off-choice returns.

The zero derivative at the origin holds for this capped example. The cap
relaxes strict monotonicity and strict concavity. Smoothness at all joins
and the remaining Chapter 5 shape restrictions are outside the result.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookRepair

def human (e g : ℝ) : ℝ :=
  if g = 0 then 1 else min 1 (UnifiedBookExample.model.h e g)

def model : Model := { UnifiedBookExample.model with h := human }

theorem flat_slice (e : ℝ) : model.h e 0 = 1 := by simp [model, human]

theorem origin_derivative : HasDerivAt (fun e => model.h e 0) 0 0 := by
  simpa only [flat_slice] using hasDerivAt_const (0:ℝ) (1:ℝ)

theorem origin_value : model.h 0 0 = 1 := flat_slice 0

theorem human_positive {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) : 0 < human e g := by
  unfold human
  split_ifs
  · norm_num
  · exact lt_min (by norm_num)
      (UnifiedBookExample.regular.2.2.2.2.2.2.2.1 _ _ he hg)

theorem regular : model.Regular := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg, _, hi, hj⟩ := UnifiedBookExample.regular
  exact ⟨ha, hb, hc, hd, he, hf, hg, fun _ _ he hg => human_positive he hg, hi, hj⟩

theorem book_assumptions : UnifiedBook.BookAssumptions model :=
  ⟨regular, rfl, UnifiedBookExample.book_assumptions.cheap⟩

theorem uncapped_zero_lower {e : ℝ} (he : 0 ≤ e) :
    1 ≤ UnifiedBookExample.model.h e 0 := by
  have hp : 0 ≤ e / UnifiedBookExample.scale :=
    div_nonneg he UnifiedBookExample.scale_pos.le
  have hd : 0 < 3 * (1 + e / UnifiedBookExample.scale) := by positivity
  have hf : (1:ℝ) / (3 * (1 + e / UnifiedBookExample.scale)) ≤ 1 / 3 :=
    (div_le_iff₀ hd).mpr (by nlinarith)
  change 1 ≤ (3 / 2) * Return.H (e / UnifiedBookExample.scale) 0
  simp only [Return.H, add_zero] at *
  linarith

theorem human_le_uncapped {e g : ℝ} (he : 0 ≤ e) :
    human e g ≤ UnifiedBookExample.model.h e g := by
  unfold human
  split_ifs with hg
  · subst g
    exact uncapped_zero_lower he
  · exact min_le_right _ _

/-- At and above the education threshold the chosen human capital is 3/4. -/
theorem uncapped_choice_high {g : ℝ} (hg : 1 ≤ g) :
    UnifiedBookExample.model.h (UnifiedBookExample.model.E g) g = 3 / 4 := by
  change (3 / 2) * Return.H
    (UnifiedBookExample.scale * Return.E g / UnifiedBookExample.scale) g = _
  rw [mul_div_cancel_left₀ _ UnifiedBookExample.scale_pos.ne']
  rcases hg.eq_or_lt with hg|hg
  · subst g
    norm_num [Return.H, Return.E]
  · rw [Return.human_capital_choice_high hg]
    norm_num

theorem uncapped_choice_le_one {g : ℝ} (hg : 0 ≤ g) :
    UnifiedBookExample.model.h (UnifiedBookExample.model.E g) g ≤ 1 := by
  by_cases h1 : 1 ≤ g
  · rw [uncapped_choice_high h1]
    norm_num
  have he := Return.education_corner hg (le_of_not_ge h1)
  change (3 / 2) * Return.H
    (UnifiedBookExample.scale * Return.E g / UnifiedBookExample.scale) g ≤ _
  rw [he, mul_zero, zero_div]
  have hd : 0 < 3 + g := by linarith
  have hf : (1:ℝ) / 3 ≤ (1 + g) / (3 + g) :=
    (le_div_iff₀ hd).mpr (by linarith)
  simp only [Return.H, add_zero, mul_one]
  linarith

theorem choice_agreement {g : ℝ} (hg : 0 ≤ g) :
    model.h (model.E g) g = UnifiedBookExample.model.h (UnifiedBookExample.model.E g) g := by
  change human (UnifiedBookExample.model.E g) g = _
  unfold human
  split_ifs with hz
  · subst g
    norm_num [UnifiedBookExample.model, Return.E, Return.H]
  · exact min_eq_right (uncapped_choice_le_one hg)

theorem choice_high {g : ℝ} (hg : 1 ≤ g) : model.h (model.E g) g = 3 / 4 := by
  rw [choice_agreement (by linarith), uncapped_choice_high hg]

/-- Capping leaves the original global ratio optimum intact. -/
theorem ratio (g : ℝ) (hg : 0 ≤ g) :
    model.family.EducationDemand (fun e => model.h e g) (model.E g) := by
  have ho := UnifiedBookExample.ratio g hg
  refine ⟨ho.1, ?_⟩
  intro e he
  have hd : 0 ≤ Parent.childCost model.family.q model.family.u e :=
    (Parent.childCost_pos regular.2.2.2.2.2.1 regular.2.2.2.2.2.2.1.le he).le
  have hle := div_le_div_of_nonneg_right (human_le_uncapped (g := g) he) hd
  change human e g / Parent.childCost model.family.q model.family.u e ≤ _
  apply hle.trans
  change UnifiedBookExample.model.h e g / Parent.childCost model.family.q model.family.u e ≤
    model.h (model.E g) g / Parent.childCost model.family.q model.family.u (model.E g)
  rw [choice_agreement hg]
  exact ho.2 e he

/-- Adults' schooling matches inherited innovation, including the initial date. -/
theorem adult_choice (t : ℕ) :
    (UnifiedBookExample.history t).e = model.E (UnifiedBookExample.history t).g := by
  cases t with
  | zero =>
    change UnifiedBookExample.scale * Historical.start.e =
      UnifiedBookExample.scale * Return.E Historical.start.g
    norm_num [Historical.start, Return.E]
  | succ t =>
    rw [UnifiedBookExample.advance]
    rfl

theorem income_history (t : ℕ) :
    z model (UnifiedBookExample.history t) =
      z UnifiedBookExample.model (UnifiedBookExample.history t) := by
  have hg := (UnifiedBookExample.all_viable t).2.1
  unfold z
  rw [adult_choice t]
  rw [choice_agreement hg]
  rfl

theorem all_viable (t : ℕ) : viable model (UnifiedBookExample.history t) := by
  have hv := UnifiedBookExample.all_viable t
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, (income_history t).symm ▸ hv.2.2.2.2⟩

theorem births_history (t : ℕ) :
    births model (UnifiedBookExample.history t) =
      births UnifiedBookExample.model (UnifiedBookExample.history t) := by
  rw [births, income_history]
  rfl

theorem step_history (t : ℕ) :
    step model (UnifiedBookExample.history t) =
      step UnifiedBookExample.model (UnifiedBookExample.history t) := by
  rw [step, births_history]
  rfl

theorem entire_path (t : ℕ) :
    path model (UnifiedBookExample.transport Historical.start) t =
      UnifiedBookExample.history t := by
  induction t with
  | zero => rw [UnifiedBookExample.history, Historical.history_zero]; rfl
  | succ t ih => rw [path_step, ih, step_history, ← UnifiedBookExample.advance]

theorem consumption_history (t : ℕ) :
    consumption model (UnifiedBookExample.history t) =
      consumption UnifiedBookExample.model (UnifiedBookExample.history t) := by
  rw [consumption, income_history, births_history]
  rfl

theorem corner_calendar (t : ℕ) :
    AtMalthusianCorner model (path model (UnifiedBookExample.transport Historical.start) t) ↔
      t ≤ 2 ∨ t = 5 := by
  rw [entire_path, ← UnifiedBookExample.corner_calendar, UnifiedBookExample.entire_path]
  simp only [AtMalthusianCorner, all_viable, UnifiedBookExample.all_viable,
    consumption_history, true_and]
  rfl

theorem optimal_history (t : ℕ) :
    LogFamily.Choice model.family (z model (UnifiedBookExample.history t)) 1
      (fun e => model.h e (rate model (UnifiedBookExample.history t)))
      (births model (UnifiedBookExample.history t))
      (school model (UnifiedBookExample.history t)) := by
  have hv := all_viable t
  exact LogFamily.book_optimum regular rfl hv
    (ratio _ (regular.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1))

end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookRepair
end
