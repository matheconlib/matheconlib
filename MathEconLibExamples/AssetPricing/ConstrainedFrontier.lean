/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum variance with one-sided trading restrictions

On a convex set of payoffs, trades toward a competitor are possible but the reverse
trade may be barred. Variance minimization then gives a covariance inequality.
The general test allows different expected returns. The long-only frontier below
imposes a target mean and sector limits through its feasible set.
This example takes feasible payoffs as given and makes no claim of attainment.
-/

@[expose] public section

namespace MathEconLibExamples.ConstrainedFrontier

open MathEconLib.Probability MathEconLibExamples.PortfolioAllocation

variable {Ω I K : Type*} [Fintype Ω] (π : FinDist Ω)

private theorem variance_risk (x : Ω → ℝ) : risk π 2 x = cov π x x := by
  rw [risk_apply, div_self two_ne_zero, one_mul]

private theorem variance_slope (x d : Ω → ℝ) :
    (risk π 2).slope 0 x d = 2 * cov π x d := by
  have h := slope_risk π 2 x d
  rw [QuadraticMap.slope_apply, LinearMap.neg_apply, marginal, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  rw [QuadraticMap.slope_apply, LinearMap.zero_apply]
  linarith only [h]

/-- The covariance term measures the departure from the unconstrained gap formula. -/
theorem gap (x y : Ω → ℝ) :
    cov π y y - cov π x x =
      cov π (y - x) (y - x) + 2 * cov π x (y - x) := by
  rw [add_comm]
  simpa only [variance_risk, LinearMap.zero_apply, add_zero, variance_slope] using
    (risk π 2).add_sub_add_eq 0 x y

/-- A one-sided test for global minimum variance on any convex set of payoffs.
No common expected return, differentiability or constraint qualification is needed. -/
theorem minimum_iff {S : Set (Ω → ℝ)} (hs : Convex ℝ S) {x : Ω → ℝ} (hx : x ∈ S) :
    (∀ y ∈ S, cov π x x ≤ cov π y y) ↔ ∀ y ∈ S, 0 ≤ cov π x (y - x) := by
  simpa only [isMinOn_iff, variance_risk, LinearMap.zero_apply, add_zero, variance_slope,
    mul_nonneg_iff_of_pos_left (zero_lt_two : (0 : ℝ) < 2)] using
    QuadraticMap.isMinOn_add_iff (Q := risk π 2) (c := 0) hs hx
      (fun _ _ ↦ risk_nonneg π 2 zero_le_two _)

/-- The residual variance lower bound is exact precisely for an uncorrelated trade. -/
theorem sharp_bound {S : Set (Ω → ℝ)} (hs : Convex ℝ S) {x y : Ω → ℝ}
    (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ z ∈ S, cov π x x ≤ cov π z z) :
    cov π (y - x) (y - x) ≤ cov π y y - cov π x x ∧
      (cov π y y - cov π x x = cov π (y - x) (y - x) ↔ cov π x (y - x) = 0) := by
  have hmin : IsMinOn (fun z ↦ risk π 2 z + (0 : (Ω → ℝ) →ₗ[ℝ] ℝ) z) S x := by
    simpa only [isMinOn_iff, variance_risk, LinearMap.zero_apply, add_zero] using h
  constructor
  · simpa only [variance_risk, LinearMap.zero_apply, add_zero] using
      QuadraticMap.map_sub_le_of_isMinOn hs hx hmin hy
  · rw [gap]
    simp

variable [Fintype I] (asset : I → Ω → ℝ) (exposure : K → I → ℝ) (cap : K → ℝ) (r : ℝ)

/-- Long-only unit budgets with target mean r and arbitrary linear limits.
Zero-one rows bound sector weights. Negated rows encode minimum allocations. -/
def attainable : Set (Ω → ℝ) :=
  {x | mean π x = r ∧ ∃ w : FinDist I, w.expect asset = x ∧
    ∀ k, w.expect (exposure k) ≤ cap k}

/-- Mixing two eligible budgets preserves the return target and every limit. -/
theorem convex_attainable : Convex ℝ (attainable π asset exposure cap r) := by
  rintro x ⟨hx, w, hw, h⟩ y ⟨hy, v, hv, g⟩ a b ha hb hab
  have he : 1 - a = b := by linarith
  refine ⟨?_, FinDist.mixture ⟨a, ha, by linarith⟩ w v, ?_, fun k ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  · rw [FinDist.expect_mixture, hw, hv]
    change a • x + (1 - a) • y = _
    rw [he]
  · rw [FinDist.expect_mixture]
    change a * _ + (1 - a) * _ ≤ _
    rw [he]
    calc
      _ ≤ a * cap k + b * cap k :=
        add_le_add (mul_le_mul_of_nonneg_left (h k) ha) (mul_le_mul_of_nonneg_left (g k) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- A complete certificate for the long-only frontier with sector mandates. -/
theorem long_only_iff {x : Ω → ℝ} (hx : x ∈ attainable π asset exposure cap r) :
    (∀ y ∈ attainable π asset exposure cap r, cov π x x ≤ cov π y y) ↔
      ∀ y ∈ attainable π asset exposure cap r, 0 ≤ cov π x (y - x) :=
  minimum_iff π (convex_attainable π asset exposure cap r) hx

end MathEconLibExamples.ConstrainedFrontier
