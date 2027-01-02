/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Tactic.NormNum

/-!
# Two-state employment flows

State `0` is employed and state `1` is unemployed. An employed worker stays employed with
probability `9/10`. An unemployed worker finds employment with probability `2/5`.
The finite mixture of the stationary law with these rows returns the same law, with
employment share `4/5` and unemployment share `1/5`.
-/

@[expose] public section

namespace MathEconLib.Examples.Probability.EmploymentFlows

open MathEconLib.Probability

/-- The next-period employment law conditional on the current state. -/
noncomputable def row (i : Fin 2) : FinDist (Fin 2) :=
  if i = 0 then
    FinDist.mixture ⟨(9 : ℝ) / 10, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)
  else
    FinDist.mixture ⟨(2 : ℝ) / 5, by constructor <;> norm_num⟩
      (FinDist.pure 0) (FinDist.pure 1)

private theorem binary_mixture_mass_zero (t : unitInterval) :
    (FinDist.mixture t (FinDist.pure (0 : Fin 2)) (FinDist.pure 1)).pmf 0 = (t : ℝ) := by
  rw [FinDist.mixture_pmf, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero]

private theorem binary_mixture_mass_one (t : unitInterval) :
    (FinDist.mixture t (FinDist.pure (0 : Fin 2)) (FinDist.pure 1)).pmf 1 = 1 - (t : ℝ) := by
  rw [FinDist.mixture_pmf, FinDist.pure_pmf_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    FinDist.pure_pmf_self, mul_zero, mul_one, zero_add]

/-- Employment comes from retention or job finding, according to the initial state. -/
theorem row_pmf_zero (i : Fin 2) : (row i).pmf 0 = if i = 0 then (9 : ℝ) / 10 else 2 / 5 := by
  by_cases hi : i = 0
  · rw [row, ite_eq_left hi, binary_mixture_mass_zero, ite_eq_left hi]
  · rw [row, ite_eq_right hi, binary_mixture_mass_zero, ite_eq_right hi]

/-- The unemployment entry is the complement of the employment entry. -/
theorem row_pmf_one (i : Fin 2) :
    (row i).pmf 1 = 1 - (if i = 0 then (9 : ℝ) / 10 else 2 / 5) := by
  by_cases hi : i = 0
  · rw [row, ite_eq_left hi, binary_mixture_mass_one, ite_eq_left hi]
  · rw [row, ite_eq_right hi, binary_mixture_mass_one, ite_eq_right hi]

/-- The stationary law places four fifths of its mass on employment. -/
noncomputable def stationaryLaw : FinDist (Fin 2) :=
  FinDist.mixture ⟨(4 : ℝ) / 5, by constructor <;> norm_num⟩
    (FinDist.pure 0) (FinDist.pure 1)

/-- The stationary employment share is four fifths. -/
theorem stationaryLaw_pmf_zero : stationaryLaw.pmf 0 = (4 : ℝ) / 5 := by
  unfold stationaryLaw
  rw [binary_mixture_mass_zero]

/-- The stationary unemployment share is one fifth. -/
theorem stationaryLaw_pmf_one : stationaryLaw.pmf 1 = (1 : ℝ) / 5 := by
  unfold stationaryLaw
  rw [binary_mixture_mass_one]
  norm_num

/-- One period of employment flows preserves the stationary law. -/
theorem finMixture_stationaryLaw : FinDist.finMixture stationaryLaw row = stationaryLaw := by
  apply FinDist.ext
  intro i
  rw [FinDist.finMixture_pmf, Fin.sum_univ_two, stationaryLaw_pmf_zero, stationaryLaw_pmf_one]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [row_pmf_zero, row_pmf_zero, stationaryLaw_pmf_zero]
    norm_num
  · rw [row_pmf_one, row_pmf_one, stationaryLaw_pmf_one]
    norm_num

end MathEconLib.Examples.Probability.EmploymentFlows
