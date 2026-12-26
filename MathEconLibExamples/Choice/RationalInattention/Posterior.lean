/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stationary posterior choice with a strict improvement

At a boundary choice one recommendation has zero probability. Holding its posterior fixed
can hide a profitable deviation. We check the three Lagrangian partial derivatives, Bayes
plausibility and a strictly better feasible choice for every matching payoff `log a`, `a > 1`.

## References

Andrew Caplin and Mark Dean (2013), *Behavioral Implications of Rational Inattention
with Shannon Entropy*, [NBER Working Paper 19318](https://www.nber.org/papers/w19318),
§2.4.1 and Appendix 11. Their example takes `a = 1 + exp 1`.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Examples.Choice.RationalInattention.Posterior

def H (x : ℝ) : ℝ := -x * Real.log x - (1 - x) * Real.log (1 - x)

def U (a p x y : ℝ) : ℝ :=
  p * (x * Real.log a + H x) + (1 - p) * ((1 - y) * Real.log a + H y) - H (1 / 2)

def Feasible (p x y : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ x ∈ Set.Icc (0 : ℝ) 1 ∧
    y ∈ Set.Icc (0 : ℝ) 1 ∧ p * x + (1 - p) * y = 1 / 2

def L (a p x y : ℝ) : ℝ := U a p x y - Real.log a * (p * x + (1 - p) * y - 1 / 2)

theorem boundary_feasible : Feasible 1 (1 / 2) (1 / 2) := by norm_num [Feasible]

theorem entropy_half : H (1 / 2) = Real.log 2 := by
  norm_num [H, Real.log_div]
  ring

private theorem entropy_deriv_half : HasDerivAt H 0 (1 / 2) := by
  have hi := hasDerivAt_id (1 / 2 : ℝ)
  have hc := (hasDerivAt_const (1 / 2 : ℝ) 1).sub hi
  have hh := (hi.neg.mul (hi.log (by norm_num))).sub
    (hc.mul (hc.log (by norm_num)))
  convert hh using 1
  · funext x
    simp [H]
  · norm_num

/-- All inequality multipliers can be zero: the equality Lagrangian is stationary. -/
theorem boundary_stationary (a : ℝ) :
    HasDerivAt (fun p ↦ L a p (1 / 2) (1 / 2)) 0 1 ∧
    HasDerivAt (fun x ↦ L a 1 x (1 / 2)) 0 (1 / 2) ∧
    HasDerivAt (fun y ↦ L a 1 (1 / 2) y) 0 (1 / 2) := by
  have hp : (fun p ↦ L a p (1 / 2) (1 / 2)) = fun _ ↦ Real.log a / 2 := by
    funext p
    unfold L U
    ring
  have hx : (fun x ↦ L a 1 x (1 / 2)) =
      fun x ↦ H x + (Real.log a / 2 - H (1 / 2)) := by
    funext x
    unfold L U
    ring
  have hy : (fun y ↦ L a 1 (1 / 2) y) = fun _ ↦ Real.log a / 2 := by
    funext y
    unfold L U
    ring
  rw [hp, hx, hy]
  exact ⟨hasDerivAt_const _ _, entropy_deriv_half.add_const _, hasDerivAt_const _ _⟩

theorem boundary_value (a : ℝ) : U a 1 (1 / 2) (1 / 2) = Real.log a / 2 := by
  unfold U
  ring

theorem signal_feasible (a : ℝ) (ha : 1 < a) :
    Feasible (1 / 2) (a / (1 + a)) (1 / (1 + a)) := by
  have hd : 0 < 1 + a := by linarith
  refine ⟨by norm_num, ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩,
    ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

theorem signal_full_support (a : ℝ) (ha : 1 < a) :
    0 < a / (1 + a) ∧ a / (1 + a) < 1 ∧
      0 < 1 / (1 + a) ∧ 1 / (1 + a) < 1 := by
  have hd : 0 < 1 + a := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith),
    div_pos zero_lt_one hd, (div_lt_one hd).mpr (by linarith)⟩

theorem signal_value (a : ℝ) (ha : 1 < a) :
    U a (1 / 2) (a / (1 + a)) (1 / (1 + a)) = Real.log ((1 + a) / 2) := by
  have hapos : 0 < a := by linarith
  have hd : 0 < 1 + a := by linarith
  have hx : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
  have hy : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp; ring
  unfold U
  rw [entropy_half]
  unfold H
  rw [hx, hy]
  rw [Real.log_div hapos.ne' hd.ne', Real.log_div one_ne_zero hd.ne',
    Real.log_div hd.ne' (by norm_num)]
  simp only [Real.log_one, zero_sub]
  field_simp
  ring

theorem signal_strictly_better (a : ℝ) (ha : 1 < a) :
    U a 1 (1 / 2) (1 / 2) < U a (1 / 2) (a / (1 + a)) (1 / (1 + a)) := by
  rw [boundary_value, signal_value a ha]
  have hapos : 0 < a := by linarith
  have hr : 0 < (1 + a) / 2 := by linarith
  have hs : a < ((1 + a) / 2) * ((1 + a) / 2) := by
    nlinarith [sq_pos_of_pos (show 0 < a - 1 by linarith)]
  have hh := Real.log_lt_log hapos hs
  rw [Real.log_mul hr.ne' hr.ne'] at hh
  linarith

theorem exp_example :
    Feasible 1 (1 / 2) (1 / 2) ∧
      U (1 + Real.exp 1) 1 (1 / 2) (1 / 2) <
        U (1 + Real.exp 1) (1 / 2)
          ((1 + Real.exp 1) / (1 + (1 + Real.exp 1)))
          (1 / (1 + (1 + Real.exp 1))) :=
  ⟨boundary_feasible, signal_strictly_better _ (by linarith [Real.exp_pos (1 : ℝ)])⟩

end MathEconLib.Examples.Choice.RationalInattention.Posterior
