/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.ConditionalExpect
import MathEconLib.Probability.FinDist.ConditionalProjection
import Mathlib.Tactic.Ring

/-!
# Covariate refinement and precision of randomized treatment contrasts

A finite type is sampled, then an independent fair coin assigns treatment.
An inverse-probability contrast adjusted by a group-specific, fixed constant
is unbiased for the population average effect. Conditional means of the sum
of both potential outcomes are oracle-optimal adjustments. Finer covariates
weakly improve oracle precision, with an exact nonnegative gap and support
equality condition. This is not a claim about estimating the oracle from
the same data, or about fixed-count or cluster-randomized designs.
-/

@[expose] public noncomputable section

open MathEconLib.Probability BigOperators

namespace MathEconLib.CausalInference.PotentialResponse

variable {I G H : Type*} [Fintype I]

/-- Independent fair randomized assignment after sampling the population type. -/
def trialLaw (d : FinDist I) : FinDist (I × Bool) := by
  classical
  exact FinDist.finMixture d fun i ↦
    (FinDist.mixture ⟨1/2, by norm_num⟩ (FinDist.pure true) (FinDist.pure false)).map
      (fun b ↦ (i, b))

/-- The randomized expectation is the average of the two arm expectations. -/
theorem expect_trialLaw (d : FinDist I) (f : I × Bool → ℝ) :
    (trialLaw d).expect f = d.expect (fun i ↦ (f (i, true) + f (i, false)) / 2) := by
  classical
  rw [trialLaw, FinDist.expect_finMixture]
  congr 1
  funext i
  rw [FinDist.expect_map, FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
  simp only [smul_eq_mul, Function.comp_apply]
  ring

/-- Fixed pretreatment adjustment of the fair inverse-probability contrast. -/
def adjustedContrast (Y : PotentialResponse Bool I ℝ) (g : I → G) (a : G → ℝ)
    (z : I × Bool) : ℝ :=
  if z.2 then 2 * Y true z.1 - a (g z.1) else -2 * Y false z.1 + a (g z.1)

/-- Every fixed adjustment is unbiased for the population average effect. -/
theorem contrast_unbiased (d : FinDist I) (Y : PotentialResponse Bool I ℝ)
    (g : I → G) (a : G → ℝ) :
    (trialLaw d).expect (adjustedContrast Y g a) =
      d.expect (fun i ↦ Y true i - Y false i) := by
  rw [expect_trialLaw]
  congr 1
  funext i
  simp [adjustedContrast]
  ring

/-- Exact mean squared error: the population effect component plus randomized
assignment noise. At the average effect, it is the variance. -/
theorem contrast_mse (d : FinDist I) (Y : PotentialResponse Bool I ℝ)
    (g : I → G) (a : G → ℝ) (target : ℝ) :
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y g a z - target)^2) =
      d.expect (fun i ↦ (Y true i - Y false i - target)^2) +
      d.expect (fun i ↦ (Y true i + Y false i - a (g i))^2) := by
  rw [expect_trialLaw, ← d.expect_add]
  congr 1
  funext i
  simp [adjustedContrast, Pi.add_apply]
  ring

variable [DecidableEq G]

/-- Oracle adjustment, including the native harmless fallback on null cells. -/
def cellMean (d : FinDist I) (g : I → G) (s : I → ℝ) (j : G) : ℝ :=
  (d.conditionalOnOrSelf {i | g i = j}).expect s

-- Retain the finite-report signatures of the original trial results.

/-- Conditional centering is orthogonal to every fixed function of the reports.
Zero-probability reports contribute exactly zero. -/
theorem center_orthogonal [Finite G] (d : FinDist I) (g : I → G) (s : I → ℝ)
    (b : G → ℝ) :
    d.expect (fun i ↦ (s i - cellMean d g s (g i)) * b (g i)) = 0 := by
  simpa only [cellMean, mul_comm] using
    (d.isFiberMean_conditionalOnOrSelf g s).expect_mul_residual_eq_zero b

/-- Exact least-squares loss from using any alternative group adjustment. -/
theorem adjustment_gap [Finite G] (d : FinDist I) (g : I → G) (s : I → ℝ) (a : G → ℝ) :
    d.expect (fun i ↦ (s i - a (g i))^2) =
      d.expect (fun i ↦ (s i - cellMean d g s (g i))^2) +
      d.expect (fun i ↦ (cellMean d g s (g i) - a (g i))^2) :=
  (d.isFiberMean_conditionalOnOrSelf g s).sq_loss_eq a

/-- The exact extra precision of a deterministic report refinement:
compare oracle adjustments from coarse and fine reports. -/
theorem refinement_mse_gap [Finite G] [DecidableEq H] (d : FinDist I)
    (Y : PotentialResponse Bool I ℝ) (g : I → G) (k : G → H) (target : ℝ) :
    let s := fun i ↦ Y true i + Y false i
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y (k ∘ g)
      (cellMean d (k ∘ g) s) z - target)^2) =
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y g (cellMean d g s) z - target)^2) +
      d.expect (fun i ↦ (cellMean d g s (g i) - cellMean d (k ∘ g) s (k (g i)))^2) := by
  dsimp only
  rw [contrast_mse, contrast_mse, add_assoc]
  let s := fun i ↦ Y true i + Y false i
  exact congrArg (_ + ·) ((d.isFiberMean_conditionalOnOrSelf g s).sq_loss_eq
    (cellMean d (k ∘ g) s ∘ k))

variable [Finite G]

/-- Fine reports weakly reduce the mean squared error of the oracle contrast. -/
theorem refined_mse_le [DecidableEq H] (d : FinDist I)
    (Y : PotentialResponse Bool I ℝ) (g : I → G) (k : G → H) (target : ℝ) :
    let s := fun i ↦ Y true i + Y false i
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y g (cellMean d g s) z - target)^2) ≤
      (trialLaw d).expect (fun z ↦ (adjustedContrast Y (k ∘ g)
        (cellMean d (k ∘ g) s) z - target)^2) := by
  dsimp only
  rw [refinement_mse_gap d Y g k target]
  exact le_add_of_nonneg_right (d.expect_nonneg _ fun _ ↦ sq_nonneg _)

/-- Oracle precision is unchanged precisely when the fine and coarse conditional
adjustments agree on every positive-mass type. -/
theorem refinement_no_gain_iff [DecidableEq H] (d : FinDist I)
    (Y : PotentialResponse Bool I ℝ) (g : I → G) (k : G → H) (target : ℝ) :
    let s := fun i ↦ Y true i + Y false i
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y (k ∘ g)
      (cellMean d (k ∘ g) s) z - target)^2) =
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y g (cellMean d g s) z - target)^2) ↔
      ∀ i, 0 < d.pmf i →
        cellMean d g s (g i) = cellMean d (k ∘ g) s (k (g i)) := by
  dsimp only
  rw [refinement_mse_gap d Y g k target, add_eq_left]
  let s := fun i ↦ Y true i + Y false i
  exact d.expect_sq_sub_eq_zero_iff (fun i ↦ cellMean d g s (g i))
    (fun i ↦ cellMean d (k ∘ g) s (k (g i)))

end MathEconLib.CausalInference.PotentialResponse

