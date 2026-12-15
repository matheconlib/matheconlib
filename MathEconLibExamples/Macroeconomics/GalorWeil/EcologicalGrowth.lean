/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.AutonomousInnovation
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnvironmentalThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective land, renewable resources and autonomous innovation

A discrete-generation extension of Galor and Weil (2000), equations (6)–(16).
`World` keeps the production identity x L = A R explicit. Households choose schooling
and children at the current wage, anticipating the rate of technical change. Their
population and the current computing footprint jointly determine next period's stock.
Resource depletion is external to each household.

Galor (2026), equations (8)–(9), motivates the autonomous channel. We use an additive
innovation rule and a relative capability growth factor 1 + λ I. These are additional
assumptions. The underlying paper instead uses CES aggregation and its own research
allocation. We allow population and education to evolve.

The recursion is total for mathematical convenience. An economic trajectory stops at
its first nonviable generation. A failure of subsistence has no demographic continuation
specified by household optimization.

## References

* [Galor and Weil (2000)](https://doi.org/10.1257/aer.90.4.806).
* [Galor (2026), The Third Great Transition](https://www.ifo.de/DocDL/cesifo1_wp13163.pdf).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

structure World where
  s : State
  A : ℝ
  M : ℝ
  R : ℝ

/-- The footprint is net pressure in stock units per generation. -/
structure Scenario where
  r : ℝ
  d : ℝ
  η : ℝ
  T : ℝ
  speed : ℝ
  compute : ℝ → ℝ

def flow (p : Scenario) (w : World) := autonomous p.T w.M w.A

def engine (P : Model) (p : Scenario) (w : World) : Model :=
  {P with innov := fun e L => P.innov e L + flow p w}

def burden (p : Scenario) (w : World) :=
  pressure p.d w.s.L p.η (flow p w) (p.compute (flow p w))

def gross (P : Model) (p : Scenario) (w : World) :=
  1 + rate (engine P p w) w.s

def advance (P : Model) (p : Scenario) (w : World) : World :=
  ⟨resourceStep (engine P p w) w.s p.r w.R (burden p w),
    gross P p w * w.A,
    gross P p w * w.M * (1 + p.speed * flow p w),
    stockNext p.r w.R (burden p w)⟩

def run (P : Model) (p : Scenario) (w : World) (t : ℕ) := (advance P p)^[t] w

theorem run_succ (P : Model) (p : Scenario) (w : World) (t : ℕ) :
    run P p w (t + 1) = advance P p (run P p w t) :=
  Function.iterate_succ_apply' _ _ _

variable {P : Model} {p : Scenario} {w : World}

theorem engine_regular (hr : P.Regular) (hi : 0 ≤ flow p w) : (engine P p w).Regular := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := hr
  exact ⟨a, b, c, d, e, f, g, h, i, fun x L hx hL => add_nonneg (j x L hx hL) hi⟩

theorem rate_ge_flow (p : Scenario) (hr : P.Regular) (hv : viable P w.s) :
    flow p w ≤ rate (engine P p w) w.s :=
  le_add_of_nonneg_left (hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1)

/-- Any globally optimal education rule for the original household problem
continues to implement both choices at the augmented rate. -/
theorem household (hr : P.Regular) (hv : viable P w.s) (hi : 0 ≤ flow p w)
    (he : ∀ g, 0 ≤ g → P.family.EducationDemand (fun e => P.h e g) (P.E g))
    {wage : ℝ} (hw : 0 < wage) :
    P.family.IsChoice (z P w.s) wage (fun e => P.h e (rate (engine P p w) w.s))
      (births (engine P p w) w.s) (school (engine P p w) w.s) :=
  Model.family_choice (engine_regular hr hi) (s := w.s) hv hw
    (he _ (hi.trans (rate_ge_flow p hr hv)))

/-- The accounting identity survives both population changes and ecological losses. -/
theorem accounting (hr : P.Regular) (hv : viable P w.s) (hi : 0 ≤ flow p w)
    (hR : 0 < w.R) (hx : w.s.x * w.s.L = w.A * w.R) :
    (advance P p w).s.x * (advance P p w).s.L = (advance P p w).A * (advance P p w).R := by
  have hn : 0 < births (engine P p w) w.s :=
    (positive (engine_regular hr hi) (s := w.s) hv).2.2.1
  change (gross P p w / births (engine P p w) w.s * w.s.x * (advance P p w).R / w.R) *
    (births (engine P p w) w.s * w.s.L) = gross P p w * w.A * (advance P p w).R
  field_simp
  linear_combination gross P p w * (advance P p w).R * hx

theorem relative_next (P : Model) (p : Scenario) (w : World) (hg : 0 < gross P p w) :
    (advance P p w).M / (advance P p w).A =
      w.M / w.A * (1 + p.speed * flow p w) := by
  change gross P p w * w.M * _ / (gross P p w * w.A) = _
  rw [mul_div_right_comm, mul_div_mul_left _ _ hg.ne']

/-- Holding effective land per unit of knowledge fixed and shutting off AI embeds
the full original path, including the original fertility and schooling policies. -/
def benchmark : Scenario := ⟨0, 0, 0, 1, 0, fun _ => 0⟩

theorem benchmark_path (P : Model) (w : World) (hR : 0 < w.R) (hM : w.M = 0) (t : ℕ) :
    (run P benchmark w t).s = path P w.s t ∧
    (run P benchmark w t).R = w.R ∧ (run P benchmark w t).M = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl, hM⟩
  | succ t ih =>
    rw [run_succ, path_step]
    let v := run P benchmark w t
    have hr : v.R = w.R := ih.2.1
    have hm : v.M = 0 := ih.2.2
    have hf : flow benchmark v = 0 := autonomous_eq_zero_of_le (by
      change v.M ≤ 1
      rw [hm]
      exact zero_le_one)
    have he : engine P benchmark v = P := by simp [engine, hf]
    have hd : burden benchmark v = 0 := by simp [burden, benchmark, pressure]
    have hk : stockNext benchmark.r v.R (burden benchmark v) = v.R := by
      rw [hd]
      simp [stockNext, benchmark, renewal, hr, max_eq_right hR.le]
    change (advance P benchmark v).s = step P _ ∧
      (advance P benchmark v).R = w.R ∧ (advance P benchmark v).M = 0
    refine ⟨?_, hk.trans hr, ?_⟩
    · change resourceStep (engine P benchmark v) v.s benchmark.r v.R _ = _
      rw [he, ← ih.1]
      simp only [resourceStep, hk, mul_div_cancel_right₀ _ (hr.trans_ne hR.ne')]
      rfl
    · change gross P benchmark v * v.M * _ = 0
      rw [hm, mul_zero, zero_mul]

theorem stock_identity (P : Model) (p : Scenario) (w : World) (t : ℕ) :
    (run P p w t).R = stockPath p.r w.R (fun j => burden p (run P p w j)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, stockPath, ← ih]
    rfl

/-- The overshoot clock only uses pressures up to the stated horizon. -/
theorem deadline {ε : ℝ} (hr : 0 ≤ p.r) (hR : 0 ≤ w.R) (hε : 0 < ε) (N : ℕ)
    (hD : ∀ t < N, capacity p.r w.R + ε ≤ burden p (run P p w t))
    (hN : w.R ≤ (N : ℝ) * ε) : (run P p w N).R = 0 := by
  rw [stock_identity]
  exact stockPath_eq_zero_of_overshoot hr hR hε N hD hN

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
end
