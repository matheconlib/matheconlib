/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Tactic.Ring

/-!
# Peskun comparison with an exact variance gap

Keep the invariant law and centered reward fixed. Increasing every off-diagonal
transition probability decreases long-run variance if the original chain is
reversible. The new chain only needs stationarity and a Poisson solution.
The gap is a sum of two nonnegative terms, allowing equality to be tested.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P Q : α → FinDist α}
  {c v w : α → ℝ}

private theorem linear_add (d : FinDist α) (f g : α → ℝ) :
    d.expect (fun i ↦ f i + g i) = d.expect f + d.expect g := d.expect_add f g

private theorem linear_mul (d : FinDist α) (a : ℝ) (f : α → ℝ) :
    d.expect (fun i ↦ a * f i) = a * d.expect f := d.expect_smul a f

@[expose] public noncomputable section

/-- Stationary expected squared change of a state statistic. -/
def jumpEnergy (μ : FinDist α) (P : α → FinDist α) (f : α → ℝ) : ℝ :=
  μ.expect fun i ↦ (P i).expect fun j ↦ (f j - f i) ^ 2

/-- Increasing off-diagonal masses increases the energy of every statistic. -/
theorem jumpEnergy_mono (μ : FinDist α)
    (moves : ∀ i j, i ≠ j → (P i).pmf j ≤ (Q i).pmf j) (f : α → ℝ) :
    jumpEnergy μ P f ≤ jumpEnergy μ Q f := by
  apply expect_mono
  intro i
  rw [expect_eq_sum, expect_eq_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (moves i j h) (sq_nonneg _)

/-- Stationarity identifies jump energy with twice the Dirichlet form. -/
theorem jumpEnergy_eq (stat : finMixture μ P = μ) (f : α → ℝ) :
    jumpEnergy μ P f = 2 * μ.expect (fun i ↦ f i * (f i - (P i).expect f)) := by
  have row (i : α) : (P i).expect (fun j ↦ (f j - f i) ^ 2) =
      (P i).expect (fun j ↦ f j ^ 2) - f i ^ 2 + 2 * (f i * (f i - (P i).expect f)) := by
    simp only [sub_sq, mul_right_comm (2 : ℝ) (f _) (f i), linear_add, expect_sub,
      linear_mul, expect_const]
    ring
  unfold jumpEnergy
  simp only [row, linear_add, expect_sub, linear_mul]
  rw [← expect_finMixture, stat, sub_self, zero_add]

/-- Removing the predictable squared drift leaves the innovation rate. -/
theorem jumpEnergy_split (μ : FinDist α) (hv : ∀ i, c i = v i - (P i).expect v) :
    jumpEnergy μ P v = μ.expect (fun i ↦ (P i).expect fun j ↦
      (v j - (P i).expect v) ^ 2) + μ.expect (fun i ↦ c i ^ 2) := by
  rw [← linear_add]
  apply congrArg μ.expect
  funext i
  rw [hv]
  simp only [sub_sq, mul_right_comm (2 : ℝ) (v _) (v i),
    mul_right_comm (2 : ℝ) (v _) ((P i).expect v), linear_add, expect_sub,
    linear_mul, expect_const]
  ring

/-- Exact Peskun gap. Self-adjointness is needed only for the old kernel. -/
theorem peskun_gap (hp : finMixture μ P = μ) (hq : finMixture μ Q = μ)
    (symm : ∀ f g : α → ℝ, μ.expect (fun i ↦ (P i).expect f * g i) =
      μ.expect (fun i ↦ f i * (P i).expect g))
    (hv : ∀ i, c i = v i - (P i).expect v) (hw : ∀ i, c i = w i - (Q i).expect w) :
    μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) -
      μ.expect (fun i ↦ (Q i).expect fun j ↦ (w j - (Q i).expect w) ^ 2) =
      jumpEnergy μ P (v - w) + (jumpEnergy μ Q w - jumpEnergy μ P w) := by
  have pol : jumpEnergy μ P (v - w) =
      jumpEnergy μ P v + jumpEnergy μ P w - 2 * jumpEnergy μ Q w := by
    rw [jumpEnergy_eq hp, jumpEnergy_eq hp, jumpEnergy_eq hp, jumpEnergy_eq hq]
    have eq (i : α) : (v - w) i * ((v - w) i - (P i).expect (v - w)) =
        v i * (v i - (P i).expect v) + w i * (w i - (P i).expect w) -
        2 * (w i * (w i - (Q i).expect w)) +
        (v i * (P i).expect w - (P i).expect v * w i) := by
      change (v i - w i) * (v i - w i - (P i).expect (fun k ↦ v k - w k)) = _
      rw [expect_sub, ← hw, hv]
      ring
    simp only [eq, linear_add, expect_sub, linear_mul, symm v w]
    ring
  linarith only [pol, jumpEnergy_split μ hv, jumpEnergy_split μ hw]

/-- Peskun ordering of the stationary innovation rates from reward_variance_rate. -/
theorem peskun_le (hp : finMixture μ P = μ) (hq : finMixture μ Q = μ)
    (symm : ∀ f g : α → ℝ, μ.expect (fun i ↦ (P i).expect f * g i) =
      μ.expect (fun i ↦ f i * (P i).expect g))
    (hv : ∀ i, c i = v i - (P i).expect v) (hw : ∀ i, c i = w i - (Q i).expect w)
    (moves : ∀ i j, i ≠ j → (P i).pmf j ≤ (Q i).pmf j) :
    μ.expect (fun i ↦ (Q i).expect fun j ↦ (w j - (Q i).expect w) ^ 2) ≤
      μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) := by
  rw [← sub_nonneg, peskun_gap hp hq symm hv hw]
  exact add_nonneg (μ.expect_nonneg _ fun i ↦
    (P i).expect_nonneg _ fun _ ↦ sq_nonneg _) (sub_nonneg.mpr (jumpEnergy_mono μ moves w))

/-- Strict improvement occurs precisely when the old kernel sees movement
of the potential difference or the new kernel raises the new potential's energy. -/
theorem peskun_strict_iff (hp : finMixture μ P = μ) (hq : finMixture μ Q = μ)
    (symm : ∀ f g : α → ℝ, μ.expect (fun i ↦ (P i).expect f * g i) =
      μ.expect (fun i ↦ f i * (P i).expect g))
    (hv : ∀ i, c i = v i - (P i).expect v) (hw : ∀ i, c i = w i - (Q i).expect w)
    (moves : ∀ i j, i ≠ j → (P i).pmf j ≤ (Q i).pmf j) :
    μ.expect (fun i ↦ (Q i).expect fun j ↦ (w j - (Q i).expect w) ^ 2) <
      μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) ↔
      0 < jumpEnergy μ P (v - w) ∨ jumpEnergy μ P w < jumpEnergy μ Q w := by
  rw [← sub_pos, peskun_gap hp hq symm hv hw]
  have h : 0 ≤ jumpEnergy μ P (v - w) :=
    μ.expect_nonneg _ fun i ↦ (P i).expect_nonneg _ fun _ ↦ sq_nonneg _
  have m := jumpEnergy_mono μ moves w
  constructor
  · intro e
    by_cases a : 0 < jumpEnergy μ P (v - w)
    · exact Or.inl a
    · exact Or.inr (by linarith)
  · rintro (a | a) <;> linarith

end

end MathEconLib.Probability.FinDist
