/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.AdaptiveGMM
import MathEconLibExamples.Econometrics.PetrinFull
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two fixed weights for a profiled market and survey moment

A single linear coefficient enters the market moment. The raw market and survey
moments are `(0, 1 + x)` in both stages. With stage rows `(1, c)` and `(0, d)`,
the coefficient profile is `c * (1 + x)`. Profiling removes the first weighted
coordinate, giving the effective stage rows `(0, 0)` and `(0, d)`.
The two stages use `(c, d) = (0, 1)` and `(1, 2)`.
-/

set_option linter.privateModule false

open Matrix
open MathEconLib.Examples.Econometrics

namespace PetrinStagedGMM

noncomputable section

private def raw : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun x ↦ 1 + x]

private def rawSlope : Fin 2 → ℝ := ![0, 1]

private theorem raw_hasDerivAt (k : Fin 2) : HasDerivAt (raw k) (rawSlope k) 0 := by
  fin_cases k
  · simpa [raw, rawSlope] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [raw, rawSlope] using (hasDerivAt_id' (0 : ℝ)).const_add 1

private def design : Matrix (Fin 2) Unit ℝ := fun k _ ↦ ![1, 0] k

private def profile (cross : ℝ) (_ : Unit) (x : ℝ) : ℝ := cross * (1 + x)

private def residual (cross x : ℝ) (k : Fin 2) : ℝ :=
  raw k x - ∑ a, design k a * profile cross a x

private def stageMap (cross scale : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, cross], ![0, scale]]

private def weight (cross scale : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (stageMap cross scale)ᵀ * stageMap cross scale

private theorem weight_apply (cross scale : ℝ) (i j : Fin 2) :
    weight cross scale i j = ∑ k, stageMap cross scale k i * stageMap cross scale k j :=
  rfl

private def effectiveMap (scale : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 0], ![0, scale]]

private def reweightedObjective (scale x : ℝ) : ℝ :=
  ∑ k, (∑ i, effectiveMap scale k i * raw i x) ^ 2 / 2

private def profiledObjective (cross scale x : ℝ) : ℝ :=
  (1 / 2) * (residual cross x ⬝ᵥ (weight cross scale *ᵥ residual cross x))

private theorem staged (cross scale : ℝ) :
    reweightedObjective scale = profiledObjective cross scale ∧
      HasDerivAt (reweightedObjective scale) (scale ^ 2) 0 ∧
      HasDerivAt (profiledObjective cross scale) (scale ^ 2) 0 := by
  have hnormal (a : Unit) :
      ∑ k, (weight cross scale *ᵥ residual cross 0) k * design k a = 0 := by
    simp [weight_apply, stageMap, residual, design, profile, raw, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hprofile (a : Unit) : HasDerivAt (profile cross a) cross 0 := by
    change HasDerivAt (fun x : ℝ ↦ cross * (1 + x)) cross 0
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul cross
  have hsym : (weight cross scale)ᵀ = weight cross scale := by
    simp [weight, Matrix.transpose_mul]
  refine ⟨?_, ?_, ?_⟩
  · funext x
    simp [reweightedObjective, profiledObjective, effectiveMap, weight_apply, stageMap,
      residual, design, profile, raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · convert AdaptiveGMM.score (effectiveMap scale) raw rawSlope 0 raw_hasDerivAt using 1
    · rfl
    · simp [effectiveMap, raw, rawSlope, Fin.sum_univ_two, pow_two]
  · have h := PetrinFull.profiled_quadratic_derivative (weight cross scale) design raw
      (profile cross) rawSlope (fun _ ↦ cross) 0 (1 / 2) hsym raw_hasDerivAt hprofile hnormal
    convert h using 1
    · rfl
    · simp [weight_apply, stageMap, design, profile, raw, rawSlope, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring

example :
    (reweightedObjective 1 = profiledObjective 0 1 ∧
      HasDerivAt (reweightedObjective 1) 1 0 ∧
      HasDerivAt (profiledObjective 0 1) 1 0) ∧
    (reweightedObjective 2 = profiledObjective 1 2 ∧
      HasDerivAt (reweightedObjective 2) 4 0 ∧
      HasDerivAt (profiledObjective 1 2) 4 0) := by
  constructor
  · simpa using staged 0 1
  · simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using staged 1 2

end

end PetrinStagedGMM
