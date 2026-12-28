/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.ConstraintQualifications
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear KKT: a qualified example and the cubic counterexample

1. Maximize `x` subject to `1 - x² ≥ 0`. The constraint is concave and `0` is a Slater point, so
   the KKT theorem applies at the solution `x = 1` through Slater ⇒ MFCQ ⇒ Abadie ⇒ Guignard.
   Stationarity `1 - 2λ = 0` then forces the multiplier `λ = 1/2`.
2. Maximize `-x` subject to `x³ ≥ 0` (EME Example 12.1, for maximization). The solution is `x = 0`
   but no KKT multipliers exist there, so the theorem needs its qualification: the linearizing
   cone is all of `ℝ`, while the tangent cone is `[0, ∞)`.
-/

@[expose] public section

open MathEconLib.Optimization ConstrainedProgram

namespace MathEconLibTest.Optimization.ConstraintQualifications

/-! ### Maximize `x` on the unit interval `1 - x² ≥ 0` -/

/-- Maximize `x` subject to `1 - x² ≥ 0`. -/
noncomputable def disk : ConstrainedProgram ℝ Unit Empty where
  objective x := x
  ineq _ x := 1 - x ^ 2
  eq j := j.elim

theorem one_mem_solutions : (1 : ℝ) ∈ disk.solutions := by
  refine (disk.mem_solutions_iff).2 ⟨⟨fun _ ↦ by simp [disk], fun j ↦ j.elim⟩, fun y hy ↦ ?_⟩
  have h : 0 ≤ 1 - y ^ 2 := hy.1 ()
  change y ≤ 1
  nlinarith

theorem disk_slaterCQ : disk.SlaterCQ := by
  refine ⟨fun _ ↦ ?_, ⟨Empty.elim, Empty.elim, fun j ↦ j.elim, linearIndependent_empty_type⟩,
    0, fun _ ↦ by simp [disk], fun j ↦ j.elim⟩
  have h : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := Even.convexOn_pow even_two
  have h' := h.neg.add_const 1
  convert h' using 1
  funext x
  simp [disk, sub_eq_neg_add]

theorem hasDerivAt_disk_lagrangian (lam : Unit → ℝ) (mu : Empty → ℝ) :
    HasDerivAt (disk.lagrangian lam mu) (1 - lam () * 2) 1 := by
  have h : disk.lagrangian lam mu = fun x ↦ x + lam () * (1 - x ^ 2) := by
    funext x
    simp [lagrangian, disk]
  rw [h]
  have := (hasDerivAt_id (1 : ℝ)).add (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).const_mul (lam ()))
  convert this using 1
  · rfl
  · norm_num; ring

/-- Slater gives KKT multipliers at `x = 1`, and stationarity forces `λ = 1/2`. -/
theorem disk_kkt : ∃ lam mu, disk.IsKKTPoint lam mu 1 ∧ lam () = 1 / 2 := by
  obtain ⟨lam, mu, h⟩ := (disk.isLocalSolution_of_mem_solutions one_mem_solutions)
    |>.exists_isKKTPoint_of_slaterCQ (differentiableAt_id)
      (fun _ ↦ by change DifferentiableAt ℝ (fun x : ℝ ↦ 1 - x ^ 2) 1; fun_prop) disk_slaterCQ
  refine ⟨lam, mu, h, ?_⟩
  have h0 : HasDerivAt (disk.lagrangian lam mu) 0 1 := by
    simpa using h.stationary.hasDerivAt
  have := h0.unique (hasDerivAt_disk_lagrangian lam mu)
  linarith

/-! ### The cubic counterexample -/

/-- Maximize `-x` subject to `x³ ≥ 0`. -/
noncomputable def cubic : ConstrainedProgram ℝ Unit Empty where
  objective x := -x
  ineq _ x := x ^ 3
  eq j := j.elim

theorem zero_mem_solutions : (0 : ℝ) ∈ cubic.solutions := by
  refine (cubic.mem_solutions_iff).2 ⟨⟨fun _ ↦ by simp [cubic], fun j ↦ j.elim⟩, fun y hy ↦ ?_⟩
  have h : 0 ≤ y ^ 3 := hy.1 ()
  change -y ≤ -0
  have : 0 ≤ y := by
    by_contra hy
    push Not at hy
    have : y ^ 3 < 0 := Odd.pow_neg (by decide) hy
    linarith
  linarith

/-- No KKT multipliers exist at the solution `x = 0`: the Lagrangian `-x + λ x³` has slope `-1`. -/
theorem cubic_not_kkt : ¬∃ lam mu, cubic.IsKKTPoint lam mu 0 := by
  rintro ⟨lam, mu, h⟩
  have h0 : HasDerivAt (cubic.lagrangian lam mu) 0 0 := by
    simpa using h.stationary.hasDerivAt
  have hL : cubic.lagrangian lam mu = fun x ↦ -x + lam () * x ^ 3 := by
    funext x
    simp [lagrangian, cubic]
  have h1 : HasDerivAt (cubic.lagrangian lam mu) (-1) 0 := by
    rw [hL]
    have := (hasDerivAt_neg (0 : ℝ)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (lam ()))
    convert this using 1
    simp
  have := h0.unique h1
  norm_num at this

/-- Hence the Guignard qualification fails at `0`. -/
theorem cubic_not_guignardCQ : ¬cubic.GuignardCQ 0 := fun hCQ ↦
  cubic_not_kkt <| (cubic.isLocalSolution_of_mem_solutions zero_mem_solutions)
    |>.exists_isKKTPoint_of_guignardCQ
      (by change DifferentiableAt ℝ (fun x : ℝ ↦ -x) 0; fun_prop)
      (fun _ ↦ by change DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 3) 0; fun_prop) (fun j ↦ j.elim) hCQ

end MathEconLibTest.Optimization.ConstraintQualifications
