/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import MathEconLib.Probability.FinDist.StationaryEnergy
import Mathlib.Tactic.Ring

/-!
# Long-run covariance of stationary rewards

Evaluate both centered streams along the same trajectory. Polarization uses
three second moments computed by backward recursion. The matrix for any
finite asset family is a Gram matrix on stationary transitions.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α I : Type*} [Fintype α] (μ : FinDist α) (P : α → FinDist α)

/-- Expected terminal statistic starting from state i and accumulated balance z. -/
def rewardEval (c : α → ℝ) (f : ℝ → ℝ) : ℕ → α → ℝ → ℝ
  | 0, _, z => f z
  | n + 1, i, z => (P i).expect fun j ↦ rewardEval c f n j (z + c i)

/-- Second moment of cumulative reward under the initial law. -/
def rewardSecond (c : α → ℝ) (n : ℕ) : ℝ :=
  μ.expect fun i ↦ rewardEval P c (fun z ↦ z ^ 2) n i 0

/-- One-step surprise in the potential. -/
def surprise (v : α → ℝ) (i j : α) : ℝ := v j - (P i).expect v

/-- Stationary cross moment of the innovations of two Poisson potentials. -/
def rewardCov (v w : α → ℝ) : ℝ :=
  μ.expect fun i ↦ (P i).expect fun j ↦ surprise P v i j * surprise P w i j

theorem rewardCov_comm (v w : α → ℝ) : rewardCov μ P v w = rewardCov μ P w v := by
  simp only [rewardCov, mul_comm]

variable {μ P}

/-- The cross moment per period converges even for periodic chains.
The numerator uses twice the cross product via (x+y)² − x² − y². -/
theorem reward_covariance_rate (hμ : finMixture μ P = μ) {c d v w : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0) :
    Tendsto (fun n : ℕ ↦
      (rewardSecond μ P (c + d) n - rewardSecond μ P c n - rewardSecond μ P d n) /
        (2 * n)) atTop (𝓝 (rewardCov μ P v w)) := by
  have rate (a u : α → ℝ)
      (hu : ∀ i, 0 < μ.pmf i → a i + ((P i).expect u - u i) = 0) :
      Tendsto (fun n : ℕ ↦ rewardSecond μ P a n / n) atTop
        (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦ surprise P u i j ^ 2)) :=
    reward_variance_rate hμ hu (rewardEval P a fun z ↦ z ^ 2)
      (by intros; rfl) (by intros; rfl)
  have hs := rate (c + d) (v + w) fun i hi ↦ by
    rw [Pi.add_apply, expect_add, Pi.add_apply]
    linarith only [hv i hi, hw i hi]
  have t := ((hs.sub (rate c v hv)).sub (rate d w hw)).div_const 2
  simp only [← expect_sub] at t
  have e (i j : α) : surprise P (v + w) i j ^ 2 - surprise P v i j ^ 2 -
      surprise P w i j ^ 2 = 2 * (surprise P v i j * surprise P w i j) := by
    simp only [surprise, Pi.add_apply, expect_add]
    ring
  have scale (p : FinDist α) (f : α → ℝ) :
      p.expect (fun j ↦ 2 * f j) = 2 * p.expect f := p.expect_smul 2 f
  simp only [e, scale, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at t
  refine t.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [Fintype I]

/-- Portfolio variance is the quadratic form of the covariance matrix. -/
theorem rewardCov_quadratic (μ : FinDist α) (P : α → FinDist α)
    (v : I → α → ℝ) (x : I → ℝ) :
    ∑ a, ∑ b, x a * x b * rewardCov μ P (v a) (v b) =
      μ.expect fun i ↦ (P i).expect fun j ↦ (∑ a, x a * surprise P (v a) i j) ^ 2 := by
  have swap (p : FinDist α) (f : I → α → ℝ) :
      ∑ a, p.expect (f a) = p.expect (fun i ↦ ∑ a, f a i) := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have scale (p : FinDist α) (k : ℝ) (f : α → ℝ) :
      k * p.expect f = p.expect (fun j ↦ k * f j) := (p.expect_smul k f).symm
  simp only [rewardCov, scale, swap, sq, Finset.sum_mul, Finset.mul_sum]
  congr 1
  funext i
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Positive semidefiniteness allows redundant streams and short sales. -/
theorem rewardCov_psd (μ : FinDist α) (P : α → FinDist α)
    (v : I → α → ℝ) (x : I → ℝ) :
    0 ≤ ∑ a, ∑ b, x a * x b * rewardCov μ P (v a) (v b) := by
  rw [rewardCov_quadratic]
  exact μ.expect_nonneg _ fun i ↦ (P i).expect_nonneg _ fun _ ↦ sq_nonneg _

private theorem vanishes (p : FinDist α) {f : α → ℝ} (h : ∀ i, 0 ≤ f i) :
    p.expect f = 0 ↔ ∀ i, 0 < p.pmf i → f i = 0 := by
  rw [expect_eq_sum_support]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (p.nonneg i) (h i)]
  exact ⟨fun e i hi ↦ (mul_eq_zero.mp (e i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).resolve_left hi.ne',
    fun i j hj ↦ mul_eq_zero.mpr (.inr (i j (Finset.mem_filter.mp hj).2))⟩

/-- Zero long-run risk means exact cancellation on every positive-mass edge. -/
theorem rewardCov_zero_iff (μ : FinDist α) (P : α → FinDist α)
    (v : I → α → ℝ) (x : I → ℝ) :
    (∑ a, ∑ b, x a * x b * rewardCov μ P (v a) (v b)) = 0 ↔
      ∀ i, 0 < μ.pmf i → ∀ j, 0 < (P i).pmf j → ∑ a, x a * surprise P (v a) i j = 0 := by
  rw [rewardCov_quadratic, vanishes μ (fun i ↦
    (P i).expect_nonneg _ fun _ ↦ sq_nonneg _)]
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦
    (vanishes (P i) (fun _ ↦ sq_nonneg _)).trans
      (forall_congr' fun _ ↦ forall_congr' fun _ ↦ sq_eq_zero_iff)

/-- For fixed holdings the quadratic form is the actual limiting variance rate. -/
theorem portfolio_variance_rate (hμ : finMixture μ P = μ) (c v : I → α → ℝ)
    (hv : ∀ a i, 0 < μ.pmf i → c a i + ((P i).expect (v a) - v a i) = 0)
    (x : I → ℝ) :
    Tendsto (fun n : ℕ ↦ rewardSecond μ P (fun i ↦ ∑ a, x a * c a i) n / n) atTop
      (𝓝 (∑ a, ∑ b, x a * x b * rewardCov μ P (v a) (v b))) := by
  let u := fun i ↦ ∑ a, x a * v a i
  have eu (i : α) : (P i).expect u = ∑ a, x a * (P i).expect (v a) := by
    simp only [u, expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hu (i : α) (hi : 0 < μ.pmf i) :
      (∑ a, x a * c a i) + ((P i).expect u - u i) = 0 := by
    rw [eu]
    unfold u
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    rw [← mul_sub, ← mul_add, hv a i hi, mul_zero]
  have he (i j : α) : (∑ a, x a * surprise P (v a) i j) = u j - (P i).expect u := by
    rw [eu]
    simp only [surprise, u, mul_sub, Finset.sum_sub_distrib]
  rw [rewardCov_quadratic]
  simp only [he]
  exact reward_variance_rate hμ hu (rewardEval P _ fun z ↦ z ^ 2)
    (by intros; rfl) (by intros; rfl)

/-- The entry is independent of both choices of potential. -/
theorem rewardCov_eq (hμ : finMixture μ P = μ) {c d v w v' w' : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (hw : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w - w i) = 0)
    (hv' : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v' - v' i) = 0)
    (hw' : ∀ i, 0 < μ.pmf i → d i + ((P i).expect w' - w' i) = 0) :
    rewardCov μ P v w = rewardCov μ P v' w' := by
  have eq_surprise {r a b : α → ℝ}
      (ha : ∀ i, 0 < μ.pmf i → r i + ((P i).expect a - a i) = 0)
      (hb : ∀ i, 0 < μ.pmf i → r i + ((P i).expect b - b i) = 0)
      {i j : α} (hi : 0 < μ.pmf i) (hj : 0 < (P i).pmf j) :
      surprise P a i j = surprise P b i j := by
    have h := poisson_increment_eq hμ ha hb hi hj
    unfold surprise
    linarith only [h, ha i hi, hb i hi]
  unfold rewardCov
  conv_lhs => rw [expect_eq_sum_support]
  conv_rhs => rw [expect_eq_sum_support]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (μ.pmf i • ·) ?_
  conv_lhs => rw [expect_eq_sum_support]
  conv_rhs => rw [expect_eq_sum_support]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg ((P i).pmf j • ·) ?_
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rw [eq_surprise hv hv' hi' hj', eq_surprise hw hw' hi' hj']

end MathEconLib.Probability.FinDist
