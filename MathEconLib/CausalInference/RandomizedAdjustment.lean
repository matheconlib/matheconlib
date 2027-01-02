/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.CausalInference.PotentialResponse
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Tactic.Linarith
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

variable [DecidableEq G] [Finite G]

/-- Oracle adjustment, including the native harmless fallback on null cells. -/
def cellMean (d : FinDist I) (g : I → G) (s : I → ℝ) (j : G) : ℝ :=
  (d.conditionalOnOrSelf {i | g i = j}).expect s

omit [Finite G] in
private theorem cell_center (d : FinDist I) (g : I → G) (s : I → ℝ) (j : G) :
    ∑ i with g i = j, d.pmf i * (s i - cellMean d g s j) = 0 := by
  let e : Set I := {i | g i = j}
  have h := d.probEvent_smul_expect_conditionalOnOrSelf e
    (fun i ↦ s i - cellMean d g s j)
  have hz : (d.conditionalOnOrSelf e).expect (fun i ↦ s i - cellMean d g s j) = 0 := by
    rw [FinDist.expect_sub, FinDist.expect_const]
    exact sub_self _
  rw [hz, smul_zero] at h
  simpa [e, FinDist.expect, smul_eq_mul, Finset.sum_filter, mul_ite] using h.symm

/-- Conditional centering is orthogonal to every fixed function of the reports.
Zero-probability reports contribute exactly zero. -/
theorem center_orthogonal (d : FinDist I) (g : I → G) (s : I → ℝ) (b : G → ℝ) :
    d.expect (fun i ↦ (s i - cellMean d g s (g i)) * b (g i)) = 0 := by
  let _ := Fintype.ofFinite G
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g) (by simp)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc
    _ = ∑ i with g i = j, (d.pmf i * (s i - cellMean d g s j)) * b j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, mul_assoc]
    _ = 0 := by rw [← Finset.sum_mul, cell_center, zero_mul]

/-- Exact least-squares loss from using any alternative group adjustment. -/
theorem adjustment_gap (d : FinDist I) (g : I → G) (s : I → ℝ) (a : G → ℝ) :
    d.expect (fun i ↦ (s i - a (g i))^2) =
      d.expect (fun i ↦ (s i - cellMean d g s (g i))^2) +
      d.expect (fun i ↦ (cellMean d g s (g i) - a (g i))^2) := by
  have h := center_orthogonal d g s (fun j ↦ cellMean d g s j - a j)
  have he : d.expect (fun i ↦ (s i - a (g i))^2) =
      d.expect ((fun i ↦ (s i - cellMean d g s (g i))^2) +
        ((2 : ℝ) • (fun i ↦ (s i - cellMean d g s (g i)) *
          (cellMean d g s (g i) - a (g i)))) +
        (fun i ↦ (cellMean d g s (g i) - a (g i))^2)) := by
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, FinDist.expect_add, FinDist.expect_add, FinDist.expect_smul, h, smul_zero, add_zero]

/-- The exact extra precision of a deterministic report refinement:
compare oracle adjustments from coarse and fine reports. -/
theorem refinement_mse_gap [DecidableEq H] (d : FinDist I)
    (Y : PotentialResponse Bool I ℝ) (g : I → G) (k : G → H) (target : ℝ) :
    let s := fun i ↦ Y true i + Y false i
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y (k ∘ g)
      (cellMean d (k ∘ g) s) z - target)^2) =
    (trialLaw d).expect (fun z ↦ (adjustedContrast Y g (cellMean d g s) z - target)^2) +
      d.expect (fun i ↦ (cellMean d g s (g i) - cellMean d (k ∘ g) s (k (g i)))^2) := by
  dsimp only
  rw [contrast_mse, contrast_mse]
  have h := adjustment_gap d g (fun i ↦ Y true i + Y false i)
    (fun j ↦ cellMean d (k ∘ g) (fun i ↦ Y true i + Y false i) (k j))
  change _ = _
  simp only [Function.comp_apply] at *
  linarith only [h]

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
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (d.nonneg i) (sq_nonneg _))]
  constructor
  · intro h i hi
    have hs := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (ne_of_gt hi)
    nlinarith only [hs]
  · intro h i _
    rcases eq_or_lt_of_le (d.nonneg i) with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i hp, sub_self, zero_pow (by decide), mul_zero]

end MathEconLib.CausalInference.PotentialResponse

