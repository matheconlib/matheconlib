/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.RevealedPreference.HomotheticIntegrability
import MathEconLibExamples.RevealedPreference.CobbDouglasExpenditure
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Recovering equal-share demand from its Slutsky restrictions

This test starts from the demand equations alone. The compensated quadratic form is
a negative square in relative price changes. A common proportional change gives zero.
-/

noncomputable section

open MathEconLib MathEconLib.RevealedPreference
open MathEconLibExamples.RevealedPreference.CobbDouglasExpenditure

namespace MathEconLibTest.RevealedPreference.CobbDouglasSlutsky

private theorem derivative {p : Bundle 2} (hp : p ∈ priceDomain) (i : Fin 2) :
    HasFDerivAt (fun q : Bundle 2 ↦ unitDemand q i)
      ((-((2 * p i) ^ 2)⁻¹) • ((2 : ℝ) •
        (ContinuousLinearMap.proj i : Bundle 2 →L[ℝ] ℝ))) p := by
  have hn : 2 * p i ≠ 0 := mul_ne_zero two_ne_zero (hp i).ne'
  simpa only [Function.comp_def, unitDemand, one_div] using
    (hasDerivAt_inv hn).comp_hasFDerivAt (f := fun q : Bundle 2 ↦ 2 * q i) p
      ((hasFDerivAt_apply (𝕜 := ℝ) i p).const_mul 2)

private theorem smooth {p : Bundle 2} (hp : p ∈ priceDomain) :
    DifferentiableAt ℝ unitDemand p :=
  differentiableAt_pi.mpr fun i ↦ (derivative hp i).differentiableAt

private theorem coord {p : Bundle 2} (hp : p ∈ priceDomain) (v : Bundle 2) (i : Fin 2) :
    fderiv ℝ unitDemand p v i = -((2 * p i) ^ 2)⁻¹ * (2 * v i) := by
  have h := (hasFDerivAt_pi'.mp (smooth hp).hasFDerivAt i).unique (derivative hp i)
  exact DFunLike.congr_fun h v

private theorem quadratic {p : Bundle 2} (hp : p ∈ priceDomain) (v : Bundle 2) :
    dot v (fderiv ℝ unitDemand p v) + (dot v (unitDemand p)) ^ 2 =
      -(1 / 4 : ℝ) * (v 0 / p 0 - v 1 / p 1) ^ 2 := by
  simp only [dot, dotProduct, Fin.sum_univ_two, coord hp, unitDemand]
  field_simp [(hp 0).ne', (hp 1).ne']
  ring

example {p : Bundle 2} (hp : p ∈ priceDomain) (t : ℝ) :
    dot (t • p) (fderiv ℝ unitDemand p (t • p)) + (dot (t • p) (unitDemand p)) ^ 2 = 0 := by
  rw [quadratic hp]
  simp [mul_div_cancel_right₀, (hp 0).ne', (hp 1).ne']

example : ∃ U : Utility 2, ∀ (p : priceDomain) (m : ℝ), 0 < m →
    Choice.maximizers (Preferences.Preference.ofUtility U)
      {y | Nonnegative y ∧ dot p y ≤ m} = {demand p m} := by
  have hc : Convex ℝ priceDomain := by
    intro p hp q hq a b ha hb hab i
    change 0 < a * p i + b * q i
    rcases ha.eq_or_lt with ra | ra
    · rw [← ra, zero_add] at hab
      simpa [← ra, hab] using hq i
    · exact add_pos_of_pos_of_nonneg (mul_pos ra (hp i)) (mul_nonneg hb (hq i).le)
  refine exists_utility_unique_bundle_demand_of_slutsky (b := unitDemand) hc
    isOpen_priceDomain (fun _ hp ↦ hp) (fun _ hp ↦ (smooth hp).differentiableWithinAt)
    ?_ ?_ (fun _ hp ↦ unitDemand_adding_up hp) (fun _ hp i ↦ (unitDemand_pos hp i).le)
  · intro p hp v w
    simp only [dot, dotProduct, Fin.sum_univ_two, coord hp]
    ring
  · intro p hp v
    rw [quadratic hp]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

end MathEconLibTest.RevealedPreference.CobbDouglasSlutsky
