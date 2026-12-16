/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary posterior recovery from Brier reward

For a finite signal pair, replace the full posterior by its average within each
coarse signal. The Brier loss bounds the total variation of the resulting replay.
Here `w` is the law of the garbled and fine signals, and `p` is the probability
of the true bit given the fine signal. The probabilistic interpretation takes
`p` in `[0,1]`; the mass identities themselves need no range assumption.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.BinaryRecovery

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- Posterior probability of the true bit after retaining only the garbled signal.
A null coarse signal receives value zero and has zero weight. -/
noncomputable def coarsePosterior (w : FinDist (Z × Y)) (p : Y → ℝ) (z : Z) : ℝ :=
  (∑ y, w (z, y) * p y) / ∑ y, w (z, y)

private theorem coarse_center (w : FinDist (Z × Y)) (p : Y → ℝ) (z : Z) :
    (∑ y, w (z, y) * (p y - coarsePosterior w p z)) = 0 := by
  rw [coarsePosterior, show (∑ y, w (z, y) * (p y -
        (∑ y, w (z, y) * p y) / ∑ y, w (z, y))) =
      (∑ y, w (z, y) * p y) -
        (∑ y, w (z, y)) * ((∑ y, w (z, y) * p y) / ∑ y, w (z, y)) by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]]
  by_cases h : (∑ y, w (z, y)) = 0
  · have hz : ∀ y, w (z, y) = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => w.nonneg (z, y))).mp h y
        (Finset.mem_univ y)
    simp [hz]
  · field_simp; ring

/-- Truthful expected reward for the binary Brier normalization. -/
def truthfulReward (p : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2

/-- Drop in optimal Brier reward when only the coarse signal is retained. -/
noncomputable def rewardDrop (w : FinDist (Z × Y)) (p : Y → ℝ) : ℝ :=
  ∑ zy, w zy * (truthfulReward (p zy.2) - truthfulReward (coarsePosterior w p zy.1))

/-- The binary Brier reward drop is twice the mean squared posterior change. -/
theorem rewardDrop_eq (w : FinDist (Z × Y)) (p : Y → ℝ) :
    rewardDrop w p = 2 * ∑ zy, w zy * (p zy.2 - coarsePosterior w p zy.1) ^ 2 := by
  simp only [rewardDrop, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  let q := coarsePosterior w p z
  change (∑ y, w (z, y) * (truthfulReward (p y) - truthfulReward q)) =
    2 * ∑ y, w (z, y) * (p y - q) ^ 2
  calc
    _ = ∑ y, (2 * (w (z, y) * (p y - q) ^ 2) +
        (4 * q - 2) * (w (z, y) * (p y - q))) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold truthfulReward
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show (∑ y, w (z, y) * (p y - q)) = 0 from coarse_center w p z, mul_zero, add_zero]

/-- Joint mass given the specified posterior probability of the true bit. -/
def jointMass (w : FinDist (Z × Y)) (p : Z × Y → ℝ) (b : Bool) (zy : Z × Y) : ℝ :=
  w zy * (if b then p zy else 1 - p zy)

/-- Half the L1 distance between the original and replayed laws of the bit and signal pair. -/
noncomputable def replayTV (w : FinDist (Z × Y)) (p : Y → ℝ) : ℝ :=
  (∑ zy, ∑ b : Bool,
    |jointMass w (fun zy => p zy.2) b zy -
      jointMass w (fun zy => coarsePosterior w p zy.1) b zy|) / 2

/-- The TV of binary laws with shared signal weights is mean absolute posterior change. -/
theorem replayTV_eq (w : FinDist (Z × Y)) (p : Y → ℝ) :
    replayTV w p = ∑ zy, w zy * |p zy.2 - coarsePosterior w p zy.1| := by
  unfold replayTV
  have h (zy : Z × Y) :
      (∑ b : Bool,
        |jointMass w (fun zy => p zy.2) b zy -
          jointMass w (fun zy => coarsePosterior w p zy.1) b zy|) =
        2 * (w zy * |p zy.2 - coarsePosterior w p zy.1|) := by
    rw [Fintype.sum_bool]
    simp only [jointMass, Bool.false_eq_true, if_false, if_true, ← mul_sub, abs_mul]
    rw [show 1 - p zy.2 - (1 - coarsePosterior w p zy.1) =
      -(p zy.2 - coarsePosterior w p zy.1) by ring, abs_neg, two_mul,
      abs_of_nonneg (show 0 ≤ w zy from w.nonneg zy)]
  simp_rw [h, ← Finset.mul_sum]
  ring

/-- The prior-weighted replay error is bounded by the square root of half the Brier reward drop. -/
theorem replayTV_le_sqrt (w : FinDist (Z × Y)) (p : Y → ℝ) :
    replayTV w p ≤ Real.sqrt (rewardDrop w p / 2) := by
  rw [replayTV_eq, rewardDrop_eq, mul_comm 2, mul_div_cancel_right₀ _ (by norm_num)]
  let d : Z × Y → ℝ := fun zy => p zy.2 - coarsePosterior w p zy.1
  change (∑ zy, w zy * |d zy|) ≤ Real.sqrt (∑ zy, w zy * d zy ^ 2)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun zy => w zy * |d zy|) (f := fun zy => w zy) (g := fun zy => w zy * d zy ^ 2)
    (fun zy _ => w.nonneg zy) (fun zy _ => mul_nonneg (w.nonneg zy) (sq_nonneg _))
    (fun zy _ => le_of_eq (by rw [mul_pow, sq_abs]; ring))
  rw [show (∑ zy, w zy) = 1 from w.sum_one, one_mul] at h
  calc
    _ = Real.sqrt ((∑ zy, w zy * |d zy|) ^ 2) := by
      rw [Real.sqrt_sq (show 0 ≤ ∑ zy, w zy * |d zy| from
        Finset.sum_nonneg fun zy _ => mul_nonneg (w.nonneg zy) (abs_nonneg _))]
    _ ≤ _ := Real.sqrt_le_sqrt h

/-- Replay controls the expected payoff of any fixed rule with utility in `[0,1]`.
The rule may use the fine signal, but does not need access to the garbled signal. -/
theorem payoffError_le_sqrt (w : FinDist (Z × Y)) (p : Y → ℝ)
    (u : Y → Bool → ℝ) (hu₀ : ∀ y b, 0 ≤ u y b) (hu₁ : ∀ y b, u y b ≤ 1) :
    |∑ zy, ∑ b : Bool, (jointMass w (fun zy => p zy.2) b zy -
      jointMass w (fun zy => coarsePosterior w p zy.1) b zy) * u zy.2 b| ≤
        Real.sqrt (rewardDrop w p / 2) := by
  refine le_trans ?_ (replayTV_le_sqrt w p)
  rw [replayTV_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun zy _ => ?_)
  rw [Fintype.sum_bool]
  simp only [jointMass, Bool.false_eq_true, if_false, if_true]
  rw [show
    (w zy * p zy.2 - w zy * coarsePosterior w p zy.1) * u zy.2 true +
    (w zy * (1 - p zy.2) - w zy * (1 - coarsePosterior w p zy.1)) * u zy.2 false =
      (w zy * (p zy.2 - coarsePosterior w p zy.1)) * (u zy.2 true - u zy.2 false) by ring,
    abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ w zy from w.nonneg zy)]
  have hd : |u zy.2 true - u zy.2 false| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hu₀ zy.2 true, hu₁ zy.2 false],
      by linarith [hu₁ zy.2 true, hu₀ zy.2 false]⟩
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hd (mul_nonneg (show 0 ≤ w zy from w.nonneg zy) (abs_nonneg _))

/-- Replay can only get closer when the garbled signal is forgotten. -/
theorem marginalTV_le_sqrt (w : FinDist (Z × Y)) (p : Y → ℝ) :
    (∑ y, ∑ b : Bool,
      |(∑ z, jointMass w (fun zy => p zy.2) b (z, y)) -
        ∑ z, jointMass w (fun zy => coarsePosterior w p zy.1) b (z, y)|) / 2 ≤
      Real.sqrt (rewardDrop w p / 2) := by
  refine le_trans ?_ (replayTV_le_sqrt w p)
  unfold replayTV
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

/-- The joint law of a constant garbled signal and a fair fine bit. -/
noncomputable def fairWeights : FinDist (Unit × Bool) :=
  ⟨fun _ => 1 / 2, by
    constructor
    · intro i
      norm_num
    · rw [Fintype.sum_prod_type]
      simp⟩

@[simp] theorem fairWeights_apply (zy : Unit × Bool) : fairWeights zy = 1 / 2 := rfl

/-- For a fair binary signal erased to a constant, the square-root bound is attained. -/
theorem replayTV_erasure_eq (t : ℝ) (ht : 0 ≤ t) :
    let w := fairWeights
    let p : Bool → ℝ := fun b => if b then 1 / 2 + t else 1 / 2 - t
    replayTV w p = t ∧ rewardDrop w p = 2 * t ^ 2 := by
  dsimp only
  let p : Bool → ℝ := fun b => if b then 1 / 2 + t else 1 / 2 - t
  change replayTV fairWeights p = t ∧ rewardDrop fairWeights p = 2 * t ^ 2
  have hq (z : Unit) : coarsePosterior fairWeights p z = 1 / 2 := by
    unfold coarsePosterior
    simp only [Fintype.sum_bool, fairWeights_apply, p, Bool.false_eq_true, if_false, if_true]
    ring
  rw [replayTV_eq, rewardDrop_eq]
  simp only [hq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  simp only [fairWeights_apply, p, Bool.false_eq_true, if_false, if_true]
  rw [show (1 / 2 - t) - 1 / 2 = -t by ring, show (1 / 2 + t) - 1 / 2 = t by ring,
    abs_neg, abs_of_nonneg ht]
  constructor <;> ring

end MathEconLib.Probability.BinaryRecovery
