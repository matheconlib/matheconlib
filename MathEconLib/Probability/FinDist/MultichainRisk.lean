/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Tactic.Ring

/-!
# Persistent and within-regime risk in stationary Markov rewards

A harmonic gain is constant on stationary transitions. Its dispersion across
regimes therefore contributes the square of the horizon times its variance.
The remaining variance is exactly the second moment of earnings centered at
the regime gain, including for periodic chains. The Poisson innovation
variance gives the limiting rate of this remainder.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

private theorem plus (p : FinDist α) (f h : α → ℝ) :
    p.expect (fun i ↦ f i + h i) = p.expect f + p.expect h := p.expect_add f h

private theorem scale (p : FinDist α) (a : ℝ) (f : α → ℝ) :
    p.expect (fun i ↦ a * f i) = a * p.expect f := p.expect_smul a f

private theorem on_mass (p : FinDist α) {f h : α → ℝ}
    (e : ∀ i, 0 < p.pmf i → f i = h i) : p.expect f = p.expect h := by
  rw [expect_eq_sum_support, expect_eq_sum_support]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg _ (e i (Finset.mem_filter.mp hi).2)

private theorem zero_at (p : FinDist α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f i)
    (he : p.expect f = 0) (i : α) (hi : 0 < p.pmf i) : f i = 0 := by
  rw [expect_eq_sum] at he
  simp only [smul_eq_mul] at he
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ mul_nonneg (p.nonneg j) (hf j)).mp he i (Finset.mem_univ i)
  exact (mul_eq_zero.mp h).resolve_left hi.ne'

private theorem same_gain (hμ : finMixture μ P = μ) {g : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i) (i : α) (hi : 0 < μ.pmf i)
    (j : α) (hj : 0 < (P i).pmf j) : g j = g i := by
  have e (a : α) : (P a).expect (fun b ↦ (g b - g a) ^ 2) =
      (P a).expect (fun b ↦ g b ^ 2) - g a ^ 2 := by
    simp_rw [show ∀ b, (g b - g a) ^ 2 = g b ^ 2 - 2 * g a * g b + g a ^ 2 by
      intro b; ring]
    rw [plus, expect_sub, scale, hg, expect_const]
    ring
  have z : μ.expect (fun a ↦ (P a).expect fun b ↦ (g b - g a) ^ 2) = 0 := by
    simp_rw [e]
    rw [expect_sub, ← expect_finMixture, hμ, sub_self]
  have zi := zero_at μ (fun a ↦ (P a).expect_nonneg _ fun _ ↦ sq_nonneg _) z i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (zero_at (P i) (fun _ ↦ sq_nonneg _) zi j hj))

private theorem weighted (hμ : finMixture μ P = μ) {g : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i) (f : α → ℝ) :
    μ.expect (fun i ↦ g i * (P i).expect f) = μ.expect (fun i ↦ g i * f i) := by
  conv_rhs => rw [← hμ, expect_finMixture]
  apply on_mass
  intro i hi
  rw [← scale]
  exact on_mass (P i) fun j hj ↦ by rw [same_gain hμ hg i hi j hj]

@[expose] public noncomputable section

/-- Second moment of a cumulative reward, starting with balance z. -/
def cumulativeSquare (P : α → FinDist α) (r : α → ℝ) : ℕ → α → ℝ → ℝ
  | 0, _, z => z ^ 2
  | n + 1, i, z => (P i).expect fun j ↦ cumulativeSquare P r n j (z + r i)

/-- Second moment of cumulative rewards with zero initial balance. -/
def cumulativeRisk (μ : FinDist α) (P : α → FinDist α) (r : α → ℝ) (n : ℕ) : ℝ :=
  μ.expect fun i ↦ cumulativeSquare P r n i 0

end

private theorem shift_gain (hμ : finMixture μ P = μ) {g : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i) (c : α → ℝ) (n : ℕ) (i : α)
    (hi : 0 < μ.pmf i) (z : ℝ) :
    cumulativeSquare P (c + g) n i z = cumulativeSquare P c n i (z + n * g i) := by
  induction n generalizing i z with
  | zero => simp [cumulativeSquare]
  | succ n ih =>
    rw [cumulativeSquare, cumulativeSquare]
    apply on_mass
    intro j hj
    have pos : 0 < μ.pmf j := by
      rw [← hμ, finMixture_pmf]
      exact lt_of_lt_of_le (mul_pos hi hj) (Finset.single_le_sum
        (f := fun k ↦ μ.pmf k * (P k).pmf j)
        (fun k _ ↦ mul_nonneg (μ.nonneg k) ((P k).nonneg j)) (Finset.mem_univ i))
    rw [ih j pos, same_gain hμ hg i hi j hj, Pi.add_apply, Nat.cast_succ]
    congr 1
    ring

public section

/-- Adding a persistent component to a Poisson difference adds exactly
n² times its second moment. The cross term vanishes under stationarity. -/
theorem cumulativeRisk_add_gain (hμ : finMixture μ P = μ) {c v g : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i)
    (hc : ∀ i, c i + ((P i).expect v - v i) = 0) (N : ℕ) :
    cumulativeRisk μ P (c + g) N =
      N ^ 2 * μ.expect (fun i ↦ g i ^ 2) + cumulativeRisk μ P c N := by
  let M : ℕ → α → ℝ := Nat.rec (fun _ ↦ 0) (fun _ m i ↦ c i + (P i).expect m)
  have cross (n : ℕ) : μ.expect (fun i ↦ g i * M n i) = 0 := by
    induction n with
    | zero => simp [M, expect_const]
    | succ n ih =>
      have e (i : α) : g i * M (n + 1) i =
          g i * v i - g i * (P i).expect v + g i * (P i).expect (M n) := by
        change g i * (c i + (P i).expect (M n)) = _
        rw [show c i = v i - (P i).expect v by linarith only [hc i]]
        ring
      simp_rw [e]
      rw [plus, expect_sub, weighted hμ hg v, weighted hμ hg (M n), ih, sub_self, add_zero]
  have expand (n : ℕ) (i : α) (z : ℝ) : cumulativeSquare P c n i z =
      z ^ 2 + 2 * z * M n i + cumulativeSquare P c n i 0 := by
    induction n generalizing i z with
    | zero => simp [cumulativeSquare, M]
    | succ n ih =>
      rw [cumulativeSquare, cumulativeSquare, zero_add]
      simp_rw [fun j ↦ ih j (z + c i), fun j ↦ ih j (c i)]
      rw [plus, plus, expect_const, scale, plus, plus, expect_const, scale]
      rw [show M (n + 1) i = c i + (P i).expect (M n) from rfl]
      ring
  have step (i : α) (hi : 0 < μ.pmf i) :
      cumulativeSquare P (c + g) N i 0 =
      (N : ℝ) ^ 2 * g i ^ 2 + 2 * N * (g i * M N i) + cumulativeSquare P c N i 0 := by
    rw [shift_gain hμ hg c N i hi, zero_add, expand]
    ring
  unfold cumulativeRisk
  rw [on_mass μ step, plus, plus, scale, scale, cross, mul_zero, add_zero]

end

open Filter Topology

public section

variable {r g v : α → ℝ}

/-- Stationary mean earnings equal the mean of the persistent gain. -/
theorem mean_eq_regime_gain (hμ : finMixture μ P = μ)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i) : μ.expect r = μ.expect g := by
  have e := congrArg μ.expect (funext hv)
  rw [plus, expect_sub, ← expect_finMixture, hμ, sub_self, add_zero] at e
  exact e

/-- The exact variance split at every horizon, with no class labels required.
Both terms on the right are nonnegative. -/
theorem multichain_variance (hμ : finMixture μ P = μ)
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i) (N : ℕ) :
    cumulativeRisk μ P (fun i ↦ r i - μ.expect r) N =
      N ^ 2 * μ.expect (fun i ↦ (g i - μ.expect g) ^ 2) +
        cumulativeRisk μ P (r - g) N := by
  rw [mean_eq_regime_gain hμ hv]
  have e : (fun i ↦ r i - μ.expect g) = (r - g) + fun i ↦ g i - μ.expect g := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [e]
  apply cumulativeRisk_add_gain (v := v) hμ
  · intro i
    rw [expect_sub, expect_const, hg]
  · intro i
    rw [Pi.sub_apply]
    linarith only [hv i]

/-- After subtracting the persistent component, the remaining variance per
period converges to the stationary innovation variance of the bias. -/
theorem multichain_within_rate (hμ : finMixture μ P = μ)
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i) :
    Tendsto (fun n : ℕ ↦ (cumulativeRisk μ P (fun i ↦ r i - μ.expect r) n -
      n ^ 2 * μ.expect (fun i ↦ (g i - μ.expect g) ^ 2)) / n) atTop
        (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)) := by
  simp_rw [multichain_variance hμ hg hv, add_sub_cancel_left]
  have hc (i : α) (_ : 0 < μ.pmf i) : (r - g) i + ((P i).expect v - v i) = 0 := by
    rw [Pi.sub_apply]
    linarith only [hv i]
  exact reward_variance_rate hμ hc (cumulativeSquare P (r - g))
    (by intros; rfl) (by intros; rfl)

/-- Long averaging removes within-regime noise. The variance of average
earnings converges to the variance of the gain across regimes. -/
theorem multichain_average_variance (hμ : finMixture μ P = μ)
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i) :
    Tendsto (fun n : ℕ ↦ cumulativeRisk μ P (fun i ↦ r i - μ.expect r) n / (n : ℝ) ^ 2)
      atTop (𝓝 (μ.expect fun i ↦ (g i - μ.expect g) ^ 2)) := by
  have nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    exact (eventually_ge_atTop k).mono fun n hn ↦ hk.le.trans (Nat.cast_le.mpr hn)
  have t := (multichain_within_rate hμ hg hv).div_atTop nat
  let q := μ.expect fun i ↦ (g i - μ.expect g) ^ 2
  have a := (tendsto_const_nhds (x := q)).add t
  rw [add_zero] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [q]
  rw [div_div, ← sq, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]
  ring

end

end MathEconLib.Probability.FinDist
