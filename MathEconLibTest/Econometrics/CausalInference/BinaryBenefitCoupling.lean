/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.CausalInference.BinaryBenefitCoupling
public import Mathlib.Tactic.NormNum

/-! # Fixed-marginal extreme response regressions -/

@[expose] public section

open MathEconLib.Probability
open MathEconLib.CausalInference.PotentialResponse

namespace MathEconLibTest.CausalInference.BinaryBenefitCoupling

/-- Fair arm laws with no individual response. -/
noncomputable def fairLow : FinDist (Fin 2 × Fin 2) :=
  binaryCoupling (1/2) (1/2) 0 (by norm_num) (by norm_num)

/-- Fair arm laws with opposite individual responses. -/
noncomputable def fairHigh : FinDist (Fin 2 × Fin 2) :=
  binaryCoupling (1/2) (1/2) (1/2) (by norm_num) (by norm_num)

/-- Identical control distributions. -/
theorem same_control : fairLow.map (binaryPair false) = fairHigh.map (binaryPair false) := by
  apply FinDist.ext
  intro i
  have h0 := binaryCoupling_control (1/2) (1/2) 0 (by norm_num) (by norm_num)
  have h1 := binaryCoupling_control (1/2) (1/2) (1/2) (by norm_num) (by norm_num)
  fin_cases i
  · change (fairLow.map (binaryPair false)).pmf 0 = (fairHigh.map (binaryPair false)).pmf 0
    change (fairLow.map (binaryPair false)).pmf 1 = 1/2 at h0
    change (fairHigh.map (binaryPair false)).pmf 1 = 1/2 at h1
    linarith [(fairLow.map (binaryPair false)).sum_pmf_two,
      (fairHigh.map (binaryPair false)).sum_pmf_two]
  · exact h0.trans h1.symm

/-- Identical treatment distributions. -/
theorem same_treatment : fairLow.map (binaryPair true) = fairHigh.map (binaryPair true) := by
  apply FinDist.ext
  intro i
  have h0 := binaryCoupling_treatment (1/2) (1/2) 0 (by norm_num) (by norm_num)
  have h1 := binaryCoupling_treatment (1/2) (1/2) (1/2) (by norm_num) (by norm_num)
  fin_cases i
  · change (fairLow.map (binaryPair true)).pmf 0 = (fairHigh.map (binaryPair true)).pmf 0
    change (fairLow.map (binaryPair true)).pmf 1 = 1/2 at h0
    change (fairHigh.map (binaryPair true)).pmf 1 = 1/2 at h1
    linarith [(fairLow.map (binaryPair true)).sum_pmf_two,
      (fairHigh.map (binaryPair true)).sum_pmf_two]
  · exact h0.trans h1.symm

/-- No individual benefit at the lower endpoint. -/
theorem lower_benefit : fairLow.pmf (0, 1) = 0 :=
  binaryCoupling_benefit _ _ _ _ _

/-- Half the population benefits at the upper endpoint. -/
theorem upper_benefit : fairHigh.pmf (0, 1) = 1/2 :=
  binaryCoupling_benefit _ _ _ _ _

/-- Zero squared effect at the lower endpoint. -/
theorem lower_variability :
    fairLow.expect (fun i ↦ ((i.2.val : ℝ) - i.1.val)^2) = 0 := by
  rw [effect_second_moment_eq, lower_benefit]
  change 2 * 0 - (((binaryCoupling _ _ _ _ _).map (binaryPair true)).pmf 1 -
    ((binaryCoupling _ _ _ _ _).map (binaryPair false)).pmf 1) = 0
  rw [binaryCoupling_control, binaryCoupling_treatment]
  ring

/-- Unit squared effect at the upper endpoint. -/
theorem upper_variability :
    fairHigh.expect (fun i ↦ ((i.2.val : ℝ) - i.1.val)^2) = 1 := by
  rw [effect_second_moment_eq, upper_benefit]
  change 2 * (1/2) - (((binaryCoupling _ _ _ _ _).map (binaryPair true)).pmf 1 -
    ((binaryCoupling _ _ _ _ _).map (binaryPair false)).pmf 1) = 1
  rw [binaryCoupling_control, binaryCoupling_treatment]
  ring

end MathEconLibTest.CausalInference.BinaryBenefitCoupling

