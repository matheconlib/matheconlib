/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Simplex
public import MathEconLibExamples.AssetPricing.PortfolioAllocation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# The price of replication overhead

Start with one unit of wealth and positive gross factors `x` and `y`. Divide terminal wealth
`x ^ n` by `exp (L n)` to charge for coordination (a rebate when `L n < 0`). If the result
is at most `y ^ n` at a positive horizon, the largest compatible log premium is `L n / n`.
If the log charge per period tends to `κ`, a premium below `κ` passes at all sufficiently
long horizons. At equality, the sign of the residual charge `L n - κ * n` decides the
comparison. For example, a fixed rebate excludes the tie even though it vanishes per period.

The scalar comparison assumes the power law. The application derives it for mean terminal
wealth under full reinvestment and independent draws from a fixed finite law. The logarithm
here acts on a ratio of means. Expected log growth is a different criterion.

## References

Classical tensor-power amplification. Inspired by the anonymous GL(n) contributors (2026),
[TensorPowerTrick.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Analysis/TensorPowerTrick.lean)
(Apache-2.0), `le_of_frequently_nat_mul_le_add_log` and `le_of_forall_pow_le_pow_mul_exp`.
We use a direct limit of log cost per period and weaken the power comparison from every
horizon to arbitrarily large horizons.
-/

public section

namespace MathEconLibExamples.ReplicationOverhead

open Filter MathEconLib.Probability MathEconLibExamples.PortfolioAllocation
open scoped Topology

variable {x y κ : ℝ} {L : ℕ → ℝ}

/-- Exact log-return certificate for any positive horizon and any terminal log charge. -/
theorem pow_le_iff_log_return (hx : 0 < x) (hy : 0 < y) {n : ℕ} (hn : 0 < n) (ℓ : ℝ) :
    x ^ n ≤ y ^ n * Real.exp ℓ ↔ Real.log (x / y) ≤ ℓ / n := by
  rw [mul_comm (y ^ n), ← div_le_iff₀ (pow_pos hy n), ← div_pow,
    ← Real.log_le_iff_le_exp (pow_pos (div_pos hx hy) n), Real.log_pow,
    le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)), mul_comm (Real.log _)]

/-- The limiting cost per period bounds the premium even for sparse observations. -/
theorem log_return_le_of_frequently (hx : 0 < x) (hy : 0 < y)
    (hL : Tendsto (fun n : ℕ ↦ L n / n) atTop (𝓝 κ))
    (h : ∃ᶠ n : ℕ in atTop, x ^ n ≤ y ^ n * Real.exp (L n)) :
    Real.log (x / y) ≤ κ := by
  refine ge_of_tendsto_of_frequently hL ?_
  exact (h.and_eventually (eventually_gt_atTop 0)).mono fun n hn ↦
    (pow_le_iff_log_return hx hy hn.2 (L n)).mp hn.1

/-- Exact comparison on arbitrarily large horizons. At the limiting premium, the charge
must reach its linear trend at arbitrarily large horizons, even if the gap tends to zero. -/
theorem frequently_pow_le_iff_of_tendsto (hx : 0 < x) (hy : 0 < y)
    (hL : Tendsto (fun n : ℕ ↦ L n / n) atTop (𝓝 κ)) :
    (∃ᶠ n : ℕ in atTop, x ^ n ≤ y ^ n * Real.exp (L n)) ↔
      Real.log (x / y) < κ ∨
        (Real.log (x / y) = κ ∧ ∃ᶠ n : ℕ in atTop, κ * n ≤ L n) := by
  constructor
  · intro h
    rcases (log_return_le_of_frequently hx hy hL h).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    refine Or.inr ⟨heq, (h.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
    rintro n ⟨hcost, hn⟩
    rw [← heq, ← le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
    exact (pow_le_iff_log_return hx hy hn _).mp hcost
  · rintro (hlt | ⟨heq, h⟩)
    · apply Eventually.frequently
      filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_gt_nhds hlt)]
        with n hn hcost
      exact (pow_le_iff_log_return hx hy hn _).mpr hcost.le
    refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro n ⟨hcost, hn⟩
    rw [pow_le_iff_log_return hx hy hn, heq, le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
    exact hcost

/-- Fixed and logarithmic charges vanish per period. Both coefficients may be signed. -/
theorem tendsto_log_overhead_div (C d : ℝ) :
    Tendsto (fun n : ℕ ↦ (C + d * Real.log ((n : ℝ) + 1)) / n) atTop (𝓝 0) := by
  have hs := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def, ← sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hs
  simpa [add_div, mul_div_assoc] using
    (tendsto_const_div_atTop_nhds_zero_nat C).add (hl.const_mul d)

/-- A zero strategy meets every comparison from period one on, even against zero. -/
theorem zero_factor_eventually (hy : 0 ≤ y) (L : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) ^ n ≤ y ^ n * Real.exp (L n) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [zero_pow hn.ne']
  exact mul_nonneg (pow_nonneg hy n) (Real.exp_pos _).le

/-- At zero benchmark, only zero passes on arbitrarily large horizons. -/
theorem zero_benchmark_iff (hx : 0 ≤ x) (L : ℕ → ℝ) :
    (∃ᶠ n : ℕ in atTop, x ^ n ≤ (0 : ℝ) ^ n * Real.exp (L n)) ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, hnpos⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
    rw [zero_pow hnpos.ne', zero_mul] at hn
    exact (hx.eq_or_lt.resolve_right fun hp ↦ (pow_pos hp n).not_ge hn).symm
  · rintro rfl
    exact (zero_factor_eventually le_rfl L).frequently

/-- Coordination overhead of the form `exp C * (n + 1)^d` cannot mask a higher gross
factor on arbitrarily large horizons. Zero factors are allowed. -/
theorem le_of_frequently_pow_le_log_overhead (hx : 0 ≤ x) (hy : 0 ≤ y) {C d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, x ^ n ≤ y ^ n * Real.exp (C + d * Real.log (n + 1))) :
    x ≤ y := by
  rcases hx.eq_or_lt with hzero | hx
  · exact hzero.symm.le.trans hy
  rcases hy.eq_or_lt with rfl | hy
  · exact ((zero_benchmark_iff hx.le (fun n ↦ C + d * Real.log (n + 1))).mp h).le
  have hp := log_return_le_of_frequently hx hy
    (L := fun n ↦ C + d * Real.log (n + 1)) (tendsto_log_overhead_div C d) h
  exact (div_le_one hy).mp ((Real.log_nonpos_iff (div_pos hx hy).le).mp hp)

/-- A fixed charge on top of the per-period rate affects only the tie. A negative fixed
charge (a rebate) makes the premium bound strict. -/
theorem frequently_pow_le_exp_add_iff (hx : 0 < x) (hy : 0 < y) (κ C : ℝ) :
    (∃ᶠ n : ℕ in atTop, x ^ n ≤ y ^ n * Real.exp (κ * n + C)) ↔
      Real.log (x / y) < κ ∨ (Real.log (x / y) = κ ∧ 0 ≤ C) := by
  have hL : Tendsto (fun n : ℕ ↦ (κ * n + C) / n) atTop (𝓝 κ) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat C).const_add κ
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [frequently_pow_le_iff_of_tendsto hx hy (L := fun n ↦ κ * n + C) hL]
  simp only [le_add_iff_nonneg_right, frequently_const]

/-- For a constant log cost per period the premium bound is also sufficient. -/
theorem frequently_pow_le_exp_iff (hx : 0 < x) (hy : 0 < y) (κ : ℝ) :
    (∃ᶠ n : ℕ in atTop, x ^ n ≤ y ^ n * Real.exp (κ * n)) ↔ Real.log (x / y) ≤ κ := by
  simpa only [add_zero, le_refl, and_true, ← le_iff_lt_or_eq] using
    frequently_pow_le_exp_add_iff hx hy κ 0

/-- A positive exponential charge can exactly offset a strict advantage for every horizon. -/
theorem exponential_overhead_witness (hy : 0 < y) (hκ : 0 < κ) :
    y < Real.exp κ * y ∧ ∀ n : ℕ, (Real.exp κ * y) ^ n = y ^ n * Real.exp (κ * n) := by
  refine ⟨lt_mul_of_one_lt_left hy (Real.one_lt_exp_iff.mpr hκ), fun n ↦ ?_⟩
  rw [mul_pow, mul_comm κ, Real.exp_nat_mul, mul_comm]

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω) (R : Ω → ℝ)

/-- Full reinvestment under the independent product law compounds mean gross returns.
The empty product gives one unit of initial wealth. -/
theorem mean_reinvested (n : ℕ) :
    mean (FinDist.productD (β := fun _ : Fin n ↦ Ω) (fun _ ↦ π))
      (fun ω ↦ ∏ i, R (ω i)) = (mean π R) ^ n := by
  change (∑ ω : Fin n → Ω, (∏ i, π (ω i)) • (∏ i, R (ω i))) =
    (∑ a, π a • R a) ^ n
  simp_rw [smul_eq_mul, ← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun a ↦ π a * R a) n).symm

/-- A nonnegative risky investment with full reinvestment cannot have higher mean return
than the sure benchmark if its net mean wealth is no larger at arbitrarily long horizons. -/
theorem mean_le_of_reinvested (hR : ∀ a, 0 ≤ R a) (hy : 0 ≤ y) {C d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop,
      mean (FinDist.productD (β := fun _ : Fin n ↦ Ω) (fun _ ↦ π))
        (fun ω ↦ ∏ i, R (ω i)) ≤ y ^ n * Real.exp (C + d * Real.log (n + 1))) :
    mean π R ≤ y := by
  have hmean : 0 ≤ mean π R := π.expect_nonneg R hR
  apply le_of_frequently_pow_le_log_overhead (C := C) (d := d) hmean hy
  simpa only [mean_reinvested] using h

/-- Reusing the same fair shock twice gives mean wealth two instead of one.
Identical marginals alone do not justify compounding the means. -/
theorem shared_shock :
    let R : Bool → ℝ := fun b ↦ if b then 2 else 0
    mean FinDist.uniform (fun b ↦ R b * R b) = 2 ∧ (mean FinDist.uniform R) ^ 2 = 1 := by
  change (FinDist.uniform (α := Bool)).expect (fun b ↦ (if b then 2 else 0 : ℝ) *
    (if b then 2 else 0 : ℝ)) = 2 ∧
    ((FinDist.uniform (α := Bool)).expect (fun b ↦ if b then (2 : ℝ) else 0)) ^ 2 = 1
  norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf]

end MathEconLibExamples.ReplicationOverhead
