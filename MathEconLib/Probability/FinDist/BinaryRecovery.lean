/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import MathEconLib.Probability.FinDist.CauchySchwarz
import MathEconLib.Probability.FinDist.ConditionalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary posterior recovery

The joint law `w` describes a coarse and a fine signal. Conditional on the pair, the bit has
law `p y`. Replacing this law by its average given the coarse signal loses Brier reward equal
to twice the mean squared posterior change. This controls half the ℓ¹ error even after the
coarse signal is discarded. Null rows carry zero weight throughout.

The truthful two-coordinate Brier reward is the sum of squared probabilities.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.BinaryRecovery

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Posterior probability of the true bit after retaining only the garbled signal.
A null coarse signal receives value zero and has zero weight. -/
noncomputable def coarsePosterior (w : FinDist (Z × Y)) (p : Y → FinDist Bool) (z : Z) : ℝ :=
  (∑ y, w (z, y) * p y true) / ∑ y, w (z, y)

private theorem isFiberMean_coarse [DecidableEq Z] (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    w.IsFiberMean Prod.fst (fun zy ↦ p zy.2 true) (coarsePosterior w p) := by
  intro z hp
  rw [FinDist.expect_conditionalOn, FinDist.probEvent_eq_sum_ite, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, smul_eq_mul, coarsePosterior, div_eq_inv_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp
  · rw [Finset.sum_comm]
    simp

/-- Drop in optimal Brier reward when only the coarse signal is retained. -/
noncomputable def brierRewardDrop (w : FinDist (Z × Y)) (p : Y → FinDist Bool) : ℝ :=
  let score := fun x : ℝ => x ^ 2 + (1 - x) ^ 2
  ∑ zy, w zy * (score (p zy.2 true) - score (coarsePosterior w p zy.1))

/-- The binary Brier reward drop is twice the mean squared posterior change. -/
theorem brierRewardDrop_eq (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    brierRewardDrop w p = 2 * ∑ zy, w zy * (p zy.2 true - coarsePosterior w p zy.1) ^ 2 := by
  classical
  have hc := (isFiberMean_coarse w p).expect_mul_residual_eq_zero
    (fun z ↦ 4 * coarsePosterior w p z - 2)
  rw [FinDist.expect_eq_sum] at hc
  rw [brierRewardDrop, ← add_zero (2 * _), ← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun zy _ ↦ ?_
  rw [smul_eq_mul, FinDist.pmf_eq_coe]
  ring

/-- Mass of the bit `b` and the signal pair `zy` when the bit is true with probability `q zy`.
The bit probability may depend on both signals, as the coarse posterior depends on `z`. -/
def bitSignalMass (w : FinDist (Z × Y)) (q : Z × Y → ℝ) (b : Bool) (zy : Z × Y) : ℝ :=
  w zy * (if b then q zy else 1 - q zy)

/-- Total variation (half the `ℓ¹` distance) between the true law of bit and signals and the
coarse-posterior law, which draws the bit from the coarse posterior. -/
noncomputable def coarsePosteriorTV (w : FinDist (Z × Y)) (p : Y → FinDist Bool) : ℝ :=
  (∑ zy, ∑ b : Bool,
    |bitSignalMass w (fun zy => p zy.2 true) b zy -
      bitSignalMass w (fun zy => coarsePosterior w p zy.1) b zy|) / 2

/-- The TV of binary laws with shared signal weights is mean absolute posterior change. -/
theorem coarsePosteriorTV_eq (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    coarsePosteriorTV w p = ∑ zy, w zy * |p zy.2 true - coarsePosterior w p zy.1| := by
  unfold coarsePosteriorTV
  have h (zy : Z × Y) :
      (∑ b : Bool,
        |bitSignalMass w (fun zy => p zy.2 true) b zy -
          bitSignalMass w (fun zy => coarsePosterior w p zy.1) b zy|) =
        2 * (w zy * |p zy.2 true - coarsePosterior w p zy.1|) := by
    rw [Fintype.sum_bool]
    simp only [bitSignalMass, Bool.false_eq_true, ite_false, ite_true, ← mul_sub, abs_mul]
    rw [show 1 - p zy.2 true - (1 - coarsePosterior w p zy.1) =
      -(p zy.2 true - coarsePosterior w p zy.1) by ring, abs_neg, two_mul,
      abs_of_nonneg (show 0 ≤ w zy from w.nonneg zy)]
  simp_rw [h, ← Finset.mul_sum]
  ring

/-- The coarse-posterior law is within `√(Δ / 2)` of the true law, where `Δ` is the Brier reward
drop. -/
theorem coarsePosteriorTV_le_sqrt (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    coarsePosteriorTV w p ≤ Real.sqrt (brierRewardDrop w p / 2) := by
  rw [coarsePosteriorTV_eq, brierRewardDrop_eq, mul_comm 2, mul_div_cancel_right₀ _ (by norm_num)]
  let d : Z × Y → ℝ := fun zy => p zy.2 true - coarsePosterior w p zy.1
  change (∑ zy, w zy * |d zy|) ≤ Real.sqrt (∑ zy, w zy * d zy ^ 2)
  have h := w.expect_mul_sq_le (fun zy ↦ |d zy|) (fun _ ↦ 1)
  simp only [mul_one, one_pow, FinDist.expect_const, sq_abs] at h
  simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf_eq_coe] at h
  calc
    _ = Real.sqrt ((∑ zy, w zy * |d zy|) ^ 2) := by
      rw [Real.sqrt_sq (show 0 ≤ ∑ zy, w zy * |d zy| from
        Finset.sum_nonneg fun zy _ => mul_nonneg (w.nonneg zy) (abs_nonneg _))]
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- The bound controls the expected payoff of any fixed rule with utility in `[0,1]`.
The rule may use the fine signal, but does not need access to the garbled signal. -/
theorem abs_payoff_sub_le_sqrt (w : FinDist (Z × Y)) (p : Y → FinDist Bool)
    (u : Y → Bool → ℝ) (hu₀ : ∀ y b, 0 ≤ u y b) (hu₁ : ∀ y b, u y b ≤ 1) :
    |∑ zy, ∑ b : Bool, (bitSignalMass w (fun zy => p zy.2 true) b zy -
      bitSignalMass w (fun zy => coarsePosterior w p zy.1) b zy) * u zy.2 b| ≤
        Real.sqrt (brierRewardDrop w p / 2) := by
  refine le_trans ?_ (coarsePosteriorTV_le_sqrt w p)
  rw [coarsePosteriorTV_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun zy _ => ?_)
  rw [Fintype.sum_bool]
  simp only [bitSignalMass, Bool.false_eq_true, ite_false, ite_true]
  rw [show
    (w zy * p zy.2 true - w zy * coarsePosterior w p zy.1) * u zy.2 true +
    (w zy * (1 - p zy.2 true) - w zy * (1 - coarsePosterior w p zy.1)) * u zy.2 false =
      (w zy * (p zy.2 true - coarsePosterior w p zy.1)) * (u zy.2 true - u zy.2 false) by ring,
    abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ w zy from w.nonneg zy)]
  have hd : |u zy.2 true - u zy.2 false| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hu₀ zy.2 true, hu₁ zy.2 false],
      by linarith [hu₁ zy.2 true, hu₀ zy.2 false]⟩
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hd (mul_nonneg (show 0 ≤ w zy from w.nonneg zy) (abs_nonneg _))

/-- The bound also holds for the marginal law of the bit and the fine signal. -/
theorem fineSignalTV_le_sqrt (w : FinDist (Z × Y)) (p : Y → FinDist Bool) :
    (∑ y, ∑ b : Bool,
      |(∑ z, bitSignalMass w (fun zy => p zy.2 true) b (z, y)) -
        ∑ z, bitSignalMass w (fun zy => coarsePosterior w p zy.1) b (z, y)|) / 2 ≤
      Real.sqrt (brierRewardDrop w p / 2) := by
  refine le_trans ?_ (coarsePosteriorTV_le_sqrt w p)
  unfold coarsePosteriorTV
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

end MathEconLib.Probability.BinaryRecovery
