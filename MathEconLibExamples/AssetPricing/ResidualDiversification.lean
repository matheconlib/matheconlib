/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.MultifactorPricing
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diversification with correlated residuals

A row sum of absolute covariances controls risk even for short positions. The bound
is sufficient for diversification. Signed off-diagonal contributions give a separate
exact test when the diagonal contribution vanishes.

For approximate pricing we assume a normalized discount factor prices the hedged payoff.
This is a conditional finite-market step towards Ross (1976), *The Arbitrage Theory of
Capital Asset Pricing*. Existence of such pricing factors is a separate question.
-/

@[expose] public section

namespace MathEconLibExamples.ResidualDiversification

open MathEconLib.Probability MultifactorPricing Filter Topology
open Fintype (linearCombination)

variable {Ω A K : Type*} [Fintype Ω] [Fintype A] [Fintype K]
variable (d : FinDist Ω) (e : A → Ω → ℝ) (w : A → ℝ)

private lemma pair_bound (a b c : ℝ) :
    a * (b * c) ≤ (a ^ 2 * |c| + b ^ 2 * |c|) / 2 := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    linarith [mul_nonneg (sq_nonneg (a - b)) h]
  · rw [abs_of_nonpos h]
    linarith [mul_nonneg (sq_nonneg (a + b)) (neg_nonneg.mpr h)]

/-- Each squared position pays its own absolute covariance row sum. -/
theorem variance_le_weighted_rows :
    d.variance (linearCombination ℝ e w) ≤
      ∑ i, w i ^ 2 * ∑ j, |d.covariance (e i) (e j)| := by
  let q := fun i j ↦ w i ^ 2 * |d.covariance (e i) (e j)|
  rw [variance_linearCombination]
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (q i j + q j i) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [q]
      rw [d.covariance_comm (e j) (e i)]
      exact pair_bound _ _ _
    _ = ∑ i, ∑ j, q i j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ q j i)]
      ring

/-- A uniform absolute row cap times the concentration of positions bounds risk. -/
theorem variance_le_row_cap {B : ℝ}
    (h : ∀ i, ∑ j, |d.covariance (e i) (e j)| ≤ B) :
    d.variance (linearCombination ℝ e w) ≤ B * ∑ i, w i ^ 2 := by
  refine (variance_le_weighted_rows d e w).trans ?_
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)

/-- Equal positions attain the cap when rows have the same sum and entries
are nonnegative. The identity itself only needs the signed row sums. -/
theorem equal_position_variance (a B : ℝ)
    (h : ∀ i, ∑ j, d.covariance (e i) (e j) = B) :
    d.variance (linearCombination ℝ e (fun _ ↦ a)) = B * ∑ _i : A, a ^ 2 := by
  rw [variance_linearCombination, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, h]
  ring

/-- With equal dollar shares, a row cap B gives the rate B / number of assets. -/
theorem equal_weight_bound [Nonempty A] {B : ℝ}
    (h : ∀ i, ∑ j, |d.covariance (e i) (e j)| ≤ B) :
    d.variance (linearCombination ℝ e (fun _ ↦ (Fintype.card A : ℝ)⁻¹)) ≤
      B / Fintype.card A := by
  refine (variance_le_row_cap d e _ h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, sq,
    ← mul_assoc (Fintype.card A : ℝ),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- Sharpness of the equal-weight bound for every entrywise nonnegative covariance
matrix with constant row sum, including the common shock case. -/
theorem equal_weight_attains [Nonempty A] {B : ℝ}
    (hn : ∀ i j, 0 ≤ d.covariance (e i) (e j))
    (h : ∀ i, ∑ j, |d.covariance (e i) (e j)| = B) :
    d.variance (linearCombination ℝ e (fun _ ↦ (Fintype.card A : ℝ)⁻¹)) =
      B / Fintype.card A := by
  simp only [abs_of_nonneg (hn _ _)] at h
  rw [equal_position_variance d e _ B h, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, div_eq_mul_inv, sq, ← mul_assoc (Fintype.card A : ℝ),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- An Euler equation bounds the squared mean of any hedged excess payoff.
No division by residual variance is needed, even for a perfect hedge. -/
theorem mean_sq_le_variance_mul (m r : Ω → ℝ)
    (hm : d.expect m = 1) (hr : d.expect (m * r) = 0) :
    d.expect r ^ 2 ≤ d.variance m * d.variance r := by
  have hcov : d.covariance m r = -d.expect r := by
    rw [d.covariance_apply, hr, hm, one_mul, zero_sub]
  have h (t : ℝ) :
      0 ≤ d.variance m * (t * t) + (-2 * d.expect r) * t + d.variance r := by
    have ht := d.variance_nonneg (t • m + r)
    rw [FinDist.variance, map_add, map_smul, d.covariance_comm _ m,
      d.covariance_comm (t • m + r) r, map_add, map_add, map_smul, map_smul,
      d.covariance_comm r m, hcov] at ht
    simp only [smul_eq_mul] at ht
    unfold FinDist.variance
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- With a common residual, adding assets cannot reduce its variance. -/
theorem common_shock (z : Ω → ℝ) (hw : ∑ i, w i = 1) :
    d.variance (linearCombination ℝ (fun _ : A ↦ z) w) = d.variance z := by
  rw [Fintype.linearCombination_apply, ← Finset.sum_smul, hw, one_smul]

/-- The part of risk due to distinct assets, with both signs and both orders. -/
noncomputable def crossRisk [DecidableEq A] : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, w i * (w j * d.covariance (e i) (e j))

/-- Separate own variances from the net interaction of different positions. -/
theorem variance_eq_cross_add [DecidableEq A] :
    d.variance (linearCombination ℝ e w) =
      crossRisk d e w + ∑ i, w i ^ 2 * d.variance (e i) := by
  rw [variance_linearCombination, crossRisk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [sq, mul_assoc, FinDist.variance]

section Markets

variable {S I : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, Fintype (I n)]
variable (p : ∀ n, FinDist (S n)) (r : ∀ n, I n → S n → ℝ) (u : ∀ n, I n → ℝ)

/-- A growing covariance row cap is allowed if concentration falls fast enough. -/
theorem risk_tendsto_zero {B : ℕ → ℝ}
    (h : ∀ n i, ∑ j, |(p n).covariance (r n i) (r n j)| ≤ B n)
    (hl : Tendsto (fun n ↦ B n * ∑ i, u n i ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (p n).variance (linearCombination ℝ (r n) (u n))) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (p n).variance_nonneg _)
    (fun n ↦ variance_le_row_cap (p n) (r n) (u n) (h n)) hl

/-- Once the diagonal vanishes, exactly the signed cross risk determines convergence.
Absolute covariance row control need not be necessary. -/
theorem risk_tendsto_zero_iff_cross [∀ n, DecidableEq (I n)]
    (hd : Tendsto (fun n ↦ ∑ i, u n i ^ 2 * (p n).variance (r n i)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (p n).variance (linearCombination ℝ (r n) (u n))) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ crossRisk (p n) (r n) (u n)) atTop (𝓝 0) := by
  simp only [variance_eq_cross_add]
  constructor
  · intro h
    simpa only [add_sub_cancel_right, sub_zero] using h.sub hd
  · intro h
    simpa only [add_zero] using h.add hd

/-- The squared pricing error tends to zero if discount-factor variance times
the diversification bound tends to zero. The Euler condition is on the hedge. -/
theorem pricing_error_sq_tendsto_zero (m : ∀ n, S n → ℝ) {B : ℕ → ℝ}
    (hm : ∀ n, (p n).expect (m n) = 1)
    (he : ∀ n, (p n).expect (m n * linearCombination ℝ (r n) (u n)) = 0)
    (h : ∀ n i, ∑ j, |(p n).covariance (r n i) (r n j)| ≤ B n)
    (hl : Tendsto (fun n ↦ (p n).variance (m n) * (B n * ∑ i, u n i ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (p n).expect (linearCombination ℝ (r n) (u n)) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hl
  exact (mean_sq_le_variance_mul (p n) _ _ (hm n) (he n)).trans
    (mul_le_mul_of_nonneg_left (variance_le_row_cap _ _ _ (h n)) ((p n).variance_nonneg _))

/-- Total risk vanishes exactly when both the factor portfolio and the residual
portfolio lose their risk. Orthogonality is required within each market. -/
theorem total_risk_tendsto_zero_iff {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (F : ∀ n, J n → S n → ℝ) (X : ∀ n, I n → S n → ℝ) (β : ∀ n, I n → J n → ℝ)
    (ho : ∀ n i k, (p n).covariance (F n k)
      (X n i - linearCombination ℝ (F n) (β n i)) = 0) :
    Tendsto (fun n ↦ (p n).variance (linearCombination ℝ (X n) (u n))) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (p n).variance
        (linearCombination ℝ (F n) (linearCombination ℝ (β n) (u n)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (p n).variance (linearCombination ℝ
        (fun i ↦ X n i - linearCombination ℝ (F n) (β n i)) (u n))) atTop (𝓝 0) := by
  simp_rw [fun n ↦ portfolio_variance (p n) (F n) (X n) (β n) (u n) (ho n)]
  constructor
  · intro ht
    exact ⟨squeeze_zero (fun n ↦ (p n).variance_nonneg _)
        (fun n ↦ le_add_of_nonneg_right ((p n).variance_nonneg _)) ht,
      squeeze_zero (fun n ↦ (p n).variance_nonneg _)
        (fun n ↦ le_add_of_nonneg_left ((p n).variance_nonneg _)) ht⟩
  · rintro ⟨hf, hr⟩
    simpa only [add_zero] using hf.add hr

end Markets

/-- The error in a proposed beta price is controlled even without normal equations.
Only the asset and factor Euler equations and a bound on hedge risk are needed. -/
theorem beta_price_error_sq_le (m x : Ω → ℝ) (F : K → Ω → ℝ) (β : K → ℝ)
    (hm : d.expect m = 1) (hx : d.expect (m * x) = 0)
    (hf : ∀ k, d.expect (m * F k) = 0) :
    (d.expect x - ∑ k, β k * d.expect (F k)) ^ 2 ≤
      d.variance m * d.variance (x - linearCombination ℝ F β) := by
  have he : d.expect (m * (x - linearCombination ℝ F β)) = 0 := by
    change d.expectLinearMap _ = 0
    rw [mul_sub, map_sub, d.expectLinearMap_apply (m * x), hx,
      Fintype.linearCombination_apply, Finset.mul_sum, map_sum]
    rw [Finset.sum_eq_zero, sub_zero]
    intro k _
    rw [mul_smul_comm, map_smul, d.expectLinearMap_apply, hf, smul_zero]
  have h := mean_sq_le_variance_mul d m _ hm he
  have hh : d.expect (x - linearCombination ℝ F β) = d.expect x - ∑ k, β k * d.expect (F k) := by
    change d.expectLinearMap _ = _
    rw [map_sub, Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, smul_eq_mul, FinDist.expectLinearMap_apply]
  rwa [hh] at h

end MathEconLibExamples.ResidualDiversification
