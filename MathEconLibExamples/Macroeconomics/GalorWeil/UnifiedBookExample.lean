/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook
public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedInada
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Chapter 5 normalization of the historical trajectory

Education is measured in parental time units, human capital is normalized to
one at the origin, and effective resources are rescaled inversely. Potential
income, fertility, and the complete trajectory are preserved exactly.

This verifies the core recursion and two normalizations. It does not establish
all of Chapter 5's human-capital shape restrictions, including the zero
education derivative at the origin in footnote 16, nor empirical calibration.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookExample

def scale : ℝ := 453 / 10000

def model : Model := { Historical.Inada.model with
  u := 1
  h := fun e g => (3 / 2) * Return.H (e / scale) g
  E := fun g => scale * Return.E g
  innov := fun e L => Historical.Inada.Gstar (e / scale) L }

def transport (s : State) : State := ⟨scale * s.e, s.g, (2 / 3) * s.x, s.L⟩

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem human_origin : model.h 0 0 = 1 := by
  norm_num [model, Return.H]

theorem regular : model.Regular := by
  refine ⟨by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model, Historical.Inada.model, Historical.P],
    by norm_num [model], ?_, ?_, ?_⟩
  · intro e g he hg
    exact mul_pos (by norm_num) (Return.hpos (div_nonneg he scale_pos.le) hg)
  · intro g hg
    exact mul_nonneg scale_pos.le (le_max_left _ _)
  · intro e L he hL
    exact Historical.Inada.regular_star.2.2.2.2.2.2.2.2.2
      _ _ (div_nonneg he scale_pos.le) hL

theorem book_assumptions : UnifiedBook.BookAssumptions model :=
  ⟨regular, rfl, by norm_num [model, Historical.Inada.model, Historical.P]⟩

theorem rate_transport (s : State) :
    rate model (transport s) = rate Historical.Inada.model s := by
  simp [rate, model, transport, mul_div_cancel_left₀ _ scale_pos.ne', Historical.Inada.model]

theorem school_transport (s : State) :
    school model (transport s) = scale * school Historical.Inada.model s := by
  rw [school, rate_transport]
  rfl

theorem cost_transport (e : ℝ) :
    cost model (scale * e) = cost Historical.Inada.model e := by
  simp [cost, model, Historical.Inada.model, Historical.P, scale]

theorem income_transport {s : State} (he : 0 ≤ s.e) (hg : 0 ≤ s.g) :
    z model (transport s) = z Historical.Inada.model s := by
  have hh := (Return.hpos he hg).le
  change ((3 / 2) * Return.H (scale * s.e / scale) s.g) ^ (1 / 2 : ℝ) *
      ((2 / 3) * s.x) ^ (1 - 1 / 2 : ℝ) =
    Return.H s.e s.g ^ (1 / 2 : ℝ) * s.x ^ (1 - 1 / 2 : ℝ)
  rw [mul_div_cancel_left₀ _ scale_pos.ne']
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hh), ← Real.sqrt_mul hh]
  congr 1
  ring

theorem viable_transport {s : State} (v : viable Historical.Inada.model s) :
    viable model (transport s) := by
  refine ⟨mul_nonneg scale_pos.le v.1, v.2.1,
    mul_pos (by norm_num) v.2.2.1, v.2.2.2.1, ?_⟩
  rw [income_transport v.1 v.2.1]
  exact v.2.2.2.2

theorem births_transport {s : State} (v : viable Historical.Inada.model s) :
    births model (transport s) = births Historical.Inada.model s := by
  rw [births, income_transport v.1 v.2.1, school_transport, cost_transport]
  rfl

/-- Exact conjugacy on the viable domain, not just a finite calendar check. -/
theorem step_transport {s : State} (v : viable Historical.Inada.model s) :
    step model (transport s) = transport (step Historical.Inada.model s) := by
  rw [step, school_transport, rate_transport, births_transport v]
  simp only [transport, step]
  congr 1
  ring

def history (t : ℕ) : State := transport (Historical.history t)

theorem original_viable (t : ℕ) : viable Historical.Inada.model (Historical.history t) :=
  Historical.all_viable t

theorem all_viable (t : ℕ) : viable model (history t) := viable_transport (original_viable t)

theorem advance (t : ℕ) : history (t + 1) = step model (history t) := by
  rw [history, Historical.advance, ← Historical.Inada.same_step,
    ← step_transport (original_viable t)]
  rfl

theorem entire_path (t : ℕ) : path model (transport Historical.start) t = history t := by
  induction t with
  | zero => rw [history, Historical.history_zero]; rfl
  | succ t ih => rw [path_step, ih, ← advance]

theorem income_history (t : ℕ) : z model (history t) = z Historical.P (Historical.history t) :=
  income_transport (original_viable t).1 (original_viable t).2.1

theorem consumption_transport {s : State} (v : viable Historical.Inada.model s) :
    consumption model (transport s) = consumption Historical.Inada.model s := by
  rw [consumption, income_transport v.1 v.2.1, births_transport v,
    school_transport, cost_transport]
  rfl

theorem corner_transport {s : State} (v : viable Historical.Inada.model s) :
    AtMalthusianCorner model (transport s) ↔ AtMalthusianCorner Historical.Inada.model s := by
  simp only [AtMalthusianCorner, viable_transport v, v, true_and,
    consumption_transport v, school_transport]
  change (scale * s.e = 0 ∧ consumption Historical.Inada.model s =
    Historical.Inada.model.c ∧ scale * school Historical.Inada.model s = 0) ↔ _
  simp only [mul_eq_zero, scale_pos.ne', false_or]

/-- The complete joint-corner calendar survives both normalizations. -/
theorem corner_calendar (t : ℕ) :
    AtMalthusianCorner model (path model (transport Historical.start) t) ↔ t ≤ 2 ∨ t = 5 := by
  rw [entire_path, history, corner_transport (original_viable t),
    ← Historical.Inada.entire_path]
  exact Historical.Inada.same_corner t

theorem consumption_history (t : ℕ) :
    consumption model (history t) = consumption Historical.P (Historical.history t) := by
  rw [history, consumption_transport (original_viable t), consumption,
    Historical.Inada.same_school]
  have hn : births Historical.Inada.model (Historical.history t) =
      births Historical.P (Historical.history t) := by
    rw [births, Historical.Inada.same_school]
    rfl
  rw [hn]
  rfl

theorem consumption_calendar (t : ℕ) :
    model.c < consumption model (history t) ↔ t = 4 ∨ 9 ≤ t := by
  rw [consumption_history]
  exact Historical.consumption_calendar t

end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBookExample
end
