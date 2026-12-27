/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Tactic.Ring

/-!
# Exact finite-horizon correction to stationary variance

A forward potential bounds expected cumulative rewards. A reverse potential
telescopes their covariance with the initial state. This gives bounded error
in the second moment itself, even for periodic chains. The reverse equation
is stated against test functions to avoid division by stationary masses.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}
  {c v w : α → ℝ}

private theorem avg_add (d : FinDist α) (f g : α → ℝ) :
    d.expect (fun i ↦ f i + g i) = d.expect f + d.expect g := d.expect_add f g

private theorem avg_mul (d : FinDist α) (a : ℝ) (f : α → ℝ) :
    d.expect (fun i ↦ a * f i) = a * d.expect f := d.expect_smul a f

@[expose] public noncomputable section

/-- Conditional expected reward in the next n periods. -/
def rewardMean (P : α → FinDist α) (c : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n + 1, i => c i + (P i).expect (rewardMean P c n)

/-- Reverse balance means w is the backward potential excluding today's
reward. For a reversible chain one may use w = v − c. -/
def ReverseBalance (μ : FinDist α) (P : α → FinDist α) (c w : α → ℝ) : Prop :=
  ∀ f : α → ℝ, μ.expect (fun i ↦ w i * f i) =
    μ.expect (fun i ↦ (w i + c i) * (P i).expect f)

/-- Exact correction to the stationary innovation formula of reward_variance_rate. -/
theorem reward_variance_correction (stat : finMixture μ P = μ)
    (hv : ∀ i, c i = v i - (P i).expect v) (rev : ReverseBalance μ P c w)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (N : ℕ) :
    μ.expect (fun i ↦ F N i 0) + 2 * μ.expect (fun i ↦ w i * rewardMean P c N i) =
      N * μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) := by
  have shift (n : ℕ) (i : α) (z : ℝ) :
      F n i z = F n i 0 + z ^ 2 + 2 * z * rewardMean P c n i := by
    induction n generalizing i z with
    | zero => simp [h0, rewardMean]
    | succ n ih =>
      rw [hs, hs, zero_add, rewardMean]
      conv_lhs => arg 2; ext j; rw [ih]
      conv_rhs => lhs; lhs; arg 2; ext j; rw [ih]
      simp only [avg_add, avg_mul, expect_const]
      ring
  have rate : μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) =
      μ.expect (fun i ↦ c i ^ 2 + 2 * (w i * c i)) := by
    have row (i : α) : (P i).expect (fun j ↦ (v j - (P i).expect v) ^ 2) =
        (P i).expect (fun j ↦ v j ^ 2) - ((P i).expect v) ^ 2 := by
      simp only [sub_sq, mul_right_comm (2 : ℝ) (v _) ((P i).expect v), avg_add,
        expect_sub, avg_mul, expect_const]
      ring
    simp only [row, expect_sub]
    rw [← expect_finMixture, stat, ← expect_sub]
    have eq (i : α) : v i ^ 2 - ((P i).expect v) ^ 2 =
        c i ^ 2 + 2 * (w i * c i) +
        2 * ((w i + c i) * (P i).expect v - w i * v i) := by rw [hv]; ring
    simp only [eq, avg_add, avg_mul, expect_sub, ← rev v, sub_self, mul_zero, add_zero]
  rw [rate]
  induction N with
  | zero => simp [h0, rewardMean, expect_const]
  | succ n ih =>
    have step (i : α) : F (n + 1) i 0 + 2 * (w i * rewardMean P c (n + 1) i) =
        (P i).expect (fun j ↦ F n j 0) + (c i ^ 2 + 2 * (w i * c i)) +
          2 * ((w i + c i) * (P i).expect (rewardMean P c n)) := by
      rw [hs, zero_add, rewardMean]
      conv_lhs => lhs; arg 2; ext j; rw [shift n j (c i)]
      rw [avg_add, avg_add, expect_const, avg_mul]
      ring
    rw [← avg_mul, ← avg_add]
    simp only [step, avg_add, avg_mul]
    rw [← expect_finMixture, stat, ← rev, Nat.cast_succ]
    simp only [avg_add, avg_mul] at ih
    linarith only [ih]

/-- Self-adjoint transition expectations supply the reverse witness. -/
theorem reverseBalance_of_reversible
    (symm : ∀ f g : α → ℝ, μ.expect (fun i ↦ (P i).expect f * g i) =
      μ.expect (fun i ↦ f i * (P i).expect g))
    (hv : ∀ i, c i = v i - (P i).expect v) :
    ReverseBalance μ P c (fun i ↦ v i - c i) := by
  intro f
  simpa only [hv, sub_sub_cancel, add_sub_cancel] using symm v f

/-- The absolute error in the second moment is bounded independently of N.
For a better bound one can shift the reverse potential by a constant. -/
theorem reward_variance_uniform_error (stat : finMixture μ P = μ)
    (hv : ∀ i, c i = v i - (P i).expect v) (rev : ReverseBalance μ P c w)
    {D : ℝ} (span : ∀ i j, |v i - v j| ≤ D)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i))
    (N : ℕ) :
    |μ.expect (fun i ↦ F N i 0) -
      N * μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)| ≤
      2 * (D * μ.expect (fun i ↦ |w i|)) := by
  have aux (n : ℕ) (i k : α) : |v k - (v i - rewardMean P c n i)| ≤ D := by
    induction n generalizing i with
    | zero => simpa [rewardMean] using span k i
    | succ n ih =>
      have h := (P i).abs_expect_sub_le_of_forall (fun _ ↦ v k)
        (fun j ↦ v j - rewardMean P c n j) ih
      rw [expect_const, expect_sub] at h
      rw [rewardMean, hv, show v i - (v i - (P i).expect v +
        (P i).expect (rewardMean P c n)) =
        (P i).expect v - (P i).expect (rewardMean P c n) by abel]
      exact h
  have h := reward_variance_correction stat hv rev F h0 hs N
  rw [← h, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← avg_mul, abs_le, ← neg_one_mul, ← avg_mul]
  constructor
  · apply expect_mono
    intro i
    have hi := aux N i i
    rw [sub_sub_cancel] at hi
    have b := mul_le_mul_of_nonneg_left hi (abs_nonneg (w i))
    rw [← abs_mul, mul_comm _ D] at b
    linarith [(abs_le.mp b).1]
  · apply expect_mono
    intro i
    have hi := aux N i i
    rw [sub_sub_cancel] at hi
    have b := mul_le_mul_of_nonneg_left hi (abs_nonneg (w i))
    rw [← abs_mul, mul_comm _ D] at b
    exact (abs_le.mp b).2

end

end MathEconLib.Probability.FinDist
