/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ResidualDiversification
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square-summable pricing errors and asymptotic arbitrage

The Reisman covariance estimate tests the residual variance bound against the vector
of covariances itself. A normalized discount factor turns this into a pricing bound.

The converse construction needs no discount factor. Each coordinate is a tradable
hedged payoff, for example an excess payoff less a portfolio of traded factors.
Short sales are allowed. Its mean is the pricing error. A statistical residual
alone need not be tradable. The arbitrage notion here is zero cost, eventual unit
mean and vanishing variance, without a pathwise lower bound on wealth.

See Ross (1976), *The Arbitrage Theory of Capital Asset Pricing*, Reisman (1992),
*Reference Variables, Factor Structure, and the Approximate Multibeta Representation*,
and Shanken (1992), *The Current State of the Arbitrage Pricing Theory*.
-/

@[expose] public section

namespace MathEconLibExamples.Reisman

open MathEconLib.Probability ResidualDiversification Filter Topology
open Fintype (linearCombination)

variable {Ω A : Type*} [Fintype Ω] [Fintype A]
variable (d : FinDist Ω) (e : A → Ω → ℝ) {B : ℝ}

/-- The covariance estimate allows singular residual covariance and constant references. -/
theorem covariance_sq_sum_le (z : Ω → ℝ) (hB : 0 ≤ B)
    (hr : ∀ w, d.variance (linearCombination ℝ e w) ≤ B * ∑ i, w i ^ 2) :
    ∑ i, (d.covariance z (e i)) ^ 2 ≤ B * d.variance z := by
  let a := fun i ↦ d.covariance z (e i)
  let y := linearCombination ℝ e a
  let s := ∑ i, a i ^ 2
  have hzy : d.covariance z y = s := by
    simp only [y, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul, s, a, sq]
  have h (t : ℝ) :
      0 ≤ d.variance z * (t * t) + (2 * s) * t + d.variance y := by
    have ht := d.variance_nonneg (t • z + y)
    rw [FinDist.variance, map_add, map_smul, d.covariance_comm _ z,
      d.covariance_comm (t • z + y) y, map_add, map_add, map_smul, map_smul,
      d.covariance_comm y z, hzy] at ht
    simp only [smul_eq_mul] at ht
    unfold FinDist.variance
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  change s ≤ B * d.variance z
  have hv : d.variance y ≤ B * s := hr a
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (mul_nonneg hB (d.variance_nonneg z))
  apply le_of_mul_le_mul_right _ hs
  linarith [mul_le_mul_of_nonneg_left hv (d.variance_nonneg z)]

/-- For a mean-one pricing kernel the residual mean is minus its covariance.
The bound controls the entire vector at once. -/
theorem pricing_sq_sum_le (m : Ω → ℝ) (hB : 0 ≤ B)
    (hr : ∀ w, d.variance (linearCombination ℝ e w) ≤ B * ∑ i, w i ^ 2)
    (hm : d.expect m = 1) (he : ∀ i, d.expect (m * e i) = 0) :
    ∑ i, d.expect (e i) ^ 2 ≤ B * d.variance m := by
  have h := covariance_sq_sum_le d e m hB hr
  simpa only [FinDist.covariance_apply, he, hm, one_mul, zero_sub, neg_sq] using h

/-- Positions proportional to mean errors, with the zero portfolio on a zero prefix. -/
noncomputable def positions (a : A → ℝ) (i : A) : ℝ :=
  a i * (∑ j, a j ^ 2)⁻¹

/-- A linear cost schedule need only annihilate the error direction. -/
theorem normalized_trade (a c : A → ℝ)
    (ha : ∀ i, d.expect (e i) = a i) (hc : ∑ i, a i * c i = 0)
    (hr : ∀ w, d.variance (linearCombination ℝ e w) ≤ B * ∑ i, w i ^ 2)
    (hs : 0 < ∑ i, a i ^ 2) :
    (∑ i, positions a i * c i) = 0 ∧
    d.expect (linearCombination ℝ e (positions a)) = 1 ∧
    d.variance (linearCombination ℝ e (positions a)) ≤ B * (∑ i, a i ^ 2)⁻¹ := by
  refine ⟨?_, ?_, (hr _).trans_eq ?_⟩
  · simp only [positions, mul_right_comm (a _) _ (c _), ← Finset.sum_mul, hc, zero_mul]
  · change d.expectLinearMap _ = 1
    rw [Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, smul_eq_mul, FinDist.expectLinearMap_apply, ha, positions]
    simp_rw [mul_right_comm (a _) _ (a _), ← sq]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hs.ne']
  · simp only [positions, mul_pow, ← Finset.sum_mul]
    rw [sq ((∑ i, a i ^ 2)⁻¹), ← mul_assoc (∑ i, a i ^ 2), mul_inv_cancel₀ hs.ne', one_mul]

section Prefixes

variable {S : ℕ → Type*} [∀ n, Fintype (S n)]
variable (p : ∀ n, FinDist (S n)) (r : ∀ n, Fin n → S n → ℝ)
variable (a : ℕ → ℝ) (c : ∀ n, Fin n → ℝ)

/-- Uniform finite estimates control an actual series. Only the coefficients a
must agree on overlaps, so the finite laws may live on different state spaces. -/
theorem covariance_series (z : ∀ n, S n → ℝ) {V : ℝ} (hB : 0 ≤ B)
    (hr : ∀ n w, (p n).variance (linearCombination ℝ (r n) w) ≤ B * ∑ i, w i ^ 2)
    (hv : ∀ n, (p n).variance (z n) ≤ V)
    (ha : ∀ n (i : Fin n), (p n).covariance (z n) (r n i) = a i) :
    Summable (fun i ↦ a i ^ 2) ∧ (∑' i, a i ^ 2) ≤ B * V := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, a i ^ 2 ≤ B * V := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a i ^ 2)]
    simpa only [ha] using (covariance_sq_sum_le (p n) (r n) (z n) hB (hr n)).trans
      (mul_le_mul_of_nonneg_left (hv n) hB)
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) h,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) h⟩

/-- The absolute covariance row criterion of the diversification example suffices
for square summability of the errors on traded hedges. -/
theorem pricing_series (m : ∀ n, S n → ℝ) {V : ℝ} (hB : 0 ≤ B)
    (hr : ∀ n i, ∑ j, |(p n).covariance (r n i) (r n j)| ≤ B)
    (hv : ∀ n, (p n).variance (m n) ≤ V) (hm : ∀ n, (p n).expect (m n) = 1)
    (he : ∀ n i, (p n).expect (m n * r n i) = 0)
    (ha : ∀ n (i : Fin n), (p n).expect (r n i) = a i) :
    Summable (fun i ↦ a i ^ 2) ∧ (∑' i, a i ^ 2) ≤ B * V := by
  have h := covariance_series p r (fun i ↦ -a i) m hB
    (fun n w ↦ variance_le_row_cap _ _ w (hr n)) hv (by
      intro n i
      rw [FinDist.covariance_apply, he, hm, ha, one_mul, zero_sub])
  simpa only [neg_sq] using h

/-- Mean–variance asymptotic arbitrage uses finite portfolios of the available
hedges. Cost is zero even before the first nonzero error appears. -/
def IsAsymptoticArbitrage (w : ∀ n, Fin n → ℝ) : Prop :=
  (∀ n, ∑ i, w n i * c n i = 0) ∧
  (∀ᶠ n in atTop, (p n).expect (linearCombination ℝ (r n) (w n)) = 1) ∧
  Tendsto (fun n ↦ (p n).variance (linearCombination ℝ (r n) (w n))) atTop (𝓝 0)

/-- Non-square-summable errors yield explicit arbitrage. The variance cap is
uniform across markets. No pricing kernel or lower variance bound is assumed. -/
theorem arbitrage_of_not_summable
    (ha : ∀ n (i : Fin n), (p n).expect (r n i) = a i)
    (hc : ∀ n, ∑ i : Fin n, a i * c n i = 0)
    (hr : ∀ n w, (p n).variance (linearCombination ℝ (r n) w) ≤ B * ∑ i, w i ^ 2)
    (hs : ¬ Summable (fun i ↦ a i ^ 2)) :
    IsAsymptoticArbitrage p r c (fun n ↦ positions (fun i : Fin n ↦ a i)) := by
  let s := fun n ↦ ∑ i : Fin n, a i ^ 2
  have ht : Tendsto s atTop atTop := by
    have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i ↦ sq_nonneg (a i))).mp hs
    simpa only [s, Fin.sum_univ_eq_sum_range (fun i ↦ a i ^ 2)] using h
  have hp := ht.eventually (eventually_gt_atTop (0 : ℝ))
  have htrade := fun n (hn : 0 < s n) ↦
    normalized_trade (p n) (r n) (fun i ↦ a i) (c n) (ha n) (hc n) (hr n) hn
  refine ⟨?_, hp.mono (fun n hn ↦ (htrade n hn).2.1), ?_⟩
  · intro n
    simp only [positions, mul_right_comm (a _) _ (c n _), ← Finset.sum_mul, hc, zero_mul]
  · have hz : Tendsto (fun n ↦ B * (s n)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp ht).const_mul B
    exact squeeze_zero' (Eventually.of_forall fun n ↦ (p n).variance_nonneg _)
      (hp.mono fun n hn ↦ (htrade n hn).2.2) hz

/-- A no-asymptotic-arbitrage restriction on the hedges forces square summability. -/
theorem summable_of_no_arbitrage
    (ha : ∀ n (i : Fin n), (p n).expect (r n i) = a i)
    (hc : ∀ n, ∑ i : Fin n, a i * c n i = 0)
    (hr : ∀ n w, (p n).variance (linearCombination ℝ (r n) w) ≤ B * ∑ i, w i ^ 2)
    (hna : ∀ w, ¬ IsAsymptoticArbitrage p r c w) :
    Summable (fun i ↦ a i ^ 2) := by
  by_contra hs
  exact hna _ (arbitrage_of_not_summable p r a c ha hc hr hs)

/-- In particular, errors bounded away from zero infinitely often suffice.
Each hedged excess payoff here can be entered at zero cost. -/
theorem arbitrage_of_persistent_errors {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ n (i : Fin n), (p n).expect (r n i) = a i)
    (hr : ∀ n i, ∑ j, |(p n).covariance (r n i) (r n j)| ≤ B)
    (hp : ∃ᶠ i in atTop, δ ≤ |a i|) :
    IsAsymptoticArbitrage p r (fun _ _ ↦ 0) (fun n ↦ positions (fun i : Fin n ↦ a i)) := by
  apply arbitrage_of_not_summable p r a _ ha (by simp)
    (fun n w ↦ variance_le_row_cap _ _ w (hr n))
  intro hs
  have h := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos hδ))
  obtain ⟨i, hi, hi'⟩ := (hp.and_eventually h).exists
  exact (not_le_of_gt hi') (by simpa only [sq_abs] using sq_le_sq₀ hδ.le (abs_nonneg _) |>.mpr hi)

end Prefixes

/-- Subtracting a traded factor portfolio realizes the beta pricing error as a
mean. No assertion that a regression residual is itself a security is needed. -/
theorem hedge_mean (x : Ω → ℝ) (F : A → Ω → ℝ) (β : A → ℝ) :
    d.expect (x - linearCombination ℝ F β) = d.expect x - ∑ k, β k * d.expect (F k) := by
  change d.expectLinearMap _ = _
  rw [map_sub, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, smul_eq_mul, FinDist.expectLinearMap_apply]

/-- A persistent beta pricing error gives an arbitrage in the spread between
each asset and its factor hedge, provided these spreads trade at zero initial
cost and their absolute covariance row sums are uniformly bounded. -/
theorem beta_arbitrage {S K : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, Fintype (K n)]
    (p : ∀ n, FinDist (S n)) (X : ∀ n, Fin n → S n → ℝ)
    (F : ∀ n, K n → S n → ℝ) (β : ∀ n, Fin n → K n → ℝ)
    (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ n (i : Fin n), (p n).expect (X n i) -
      ∑ k, β n i k * (p n).expect (F n k) = a i)
    (hr : ∀ n i, ∑ j, |(p n).covariance
      (X n i - linearCombination ℝ (F n) (β n i))
      (X n j - linearCombination ℝ (F n) (β n j))| ≤ B)
    (hp : ∃ᶠ i in atTop, δ ≤ |a i|) :
    IsAsymptoticArbitrage p (fun n i ↦ X n i - linearCombination ℝ (F n) (β n i))
      (fun _ _ ↦ 0) (fun n ↦ positions (fun i : Fin n ↦ a i)) := by
  apply arbitrage_of_persistent_errors p _ a hδ _ hr hp
  intro n i
  rw [hedge_mean, ha]

end MathEconLibExamples.Reisman
