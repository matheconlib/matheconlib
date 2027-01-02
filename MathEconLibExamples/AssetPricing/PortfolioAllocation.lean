/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.ForMathlib.Optimization.ConvexQuadratic
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mean–variance test for capital allocation

The alternatives are state payoffs. Constraints on the portfolios that produce them
enter through the feasible set. No inverse covariance matrix or full support is needed.
The objective is a preference assumption, with risk penalty γ / 2 per unit of variance.

See [Markowitz (1952), Portfolio Selection](https://doi.org/10.1111/j.1540-6261.1952.tb01525.x).
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib MathEconLib.Preferences MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)

/-- Expectation as a linear map on state payoffs. -/
noncomputable def mean : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun := π.expect
  map_add' := π.expect_add
  map_smul' := π.expect_smul

/-- Covariance with a given portfolio, linear in the proposed exposure. -/
noncomputable def cov (x : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun y := mean π (x * y) - mean π x * mean π y
  map_add' y z := by rw [mul_add, map_add, map_add]; ring
  map_smul' a y := by
    rw [mul_smul_comm, map_smul, map_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

/-- The two exposures enter symmetrically. -/
theorem cov_comm (x y : Ω → ℝ) : cov π x y = cov π y x := by
  change mean π (x * y) - mean π x * mean π y = mean π (y * x) - mean π y * mean π x
  rw [mul_comm x y, mul_comm (mean π x)]

/-- Diagonal covariance is the expected squared deviation. -/
theorem variance_eq (x : Ω → ℝ) :
    cov π x x = π.expect (fun w ↦ (x w - π.expect x) ^ 2) := by
  have h : (fun w ↦ (x w - π.expect x) ^ 2) =
      x * x - (2 * mean π x) • x + (fun _ ↦ (mean π x) ^ 2) := by
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    change (x w - mean π x) ^ 2 = _
    ring
  rw [h]
  change mean π (x * x) - mean π x * mean π x = mean π _
  rw [map_add, map_sub, map_smul, smul_eq_mul]
  have hc (c : ℝ) : mean π (fun _ ↦ c) = c := π.expect_const c
  rw [hc]
  ring

/-- Variance is nonnegative even with null states. -/
theorem variance_nonneg (x : Ω → ℝ) : 0 ≤ cov π x x := by
  rw [variance_eq]
  exact π.expect_nonneg _ fun _ ↦ sq_nonneg _

variable (γ : ℝ)

/-- Mean payoff net of the variance penalty. -/
noncomputable def score (x : Ω → ℝ) : ℝ := mean π x - γ / 2 * cov π x x

/-- First-order gain from an exposure at the current portfolio. -/
noncomputable def marginal (x : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  mean π - γ • cov π x

/-- The variance penalty as a quadratic form on state payoffs. -/
noncomputable def risk : QuadraticMap ℝ (Ω → ℝ) ℝ :=
  let B : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := cov π
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        rw [LinearMap.add_apply, cov_comm π _ z, map_add, cov_comm π z x, cov_comm π z y]
      map_smul' := fun a x ↦ LinearMap.ext fun z ↦ by
        rw [LinearMap.smul_apply, cov_comm π _ z, map_smul, cov_comm π z x, RingHom.id_apply] }
  LinearMap.BilinMap.toQuadraticMap ((γ / 2) • B)

/-- The risk charged on a payoff is half its variance times the risk aversion. -/
theorem risk_apply (x : Ω → ℝ) : risk π γ x = γ / 2 * cov π x x := rfl

/-- Nonnegative risk aversion makes the penalty nonnegative on all signed payoffs. -/
theorem risk_nonneg (hγ : 0 ≤ γ) (x : Ω → ℝ) : 0 ≤ risk π γ x :=
  mul_nonneg (div_nonneg hγ zero_le_two) (variance_nonneg π x)

/-- Minimizing the risk penalty less the mean maximizes the portfolio score. -/
theorem risk_add_neg_mean (x : Ω → ℝ) : risk π γ x + (-mean π) x = -score π γ x := by
  rw [risk_apply, LinearMap.neg_apply, score, neg_sub, sub_eq_add_neg]

/-- The slope of the cost is the negative of the marginal gain. -/
theorem slope_risk (x d : Ω → ℝ) : (risk π γ).slope (-mean π) x d = -marginal π γ x d := by
  rw [QuadraticMap.slope_apply, risk, LinearMap.BilinMap.polar_toQuadraticMap]
  change γ / 2 * cov π x d + γ / 2 * cov π d x + -mean π d =
    -(mean π d - γ * cov π x d)
  rw [cov_comm π d x]
  ring

/-- Portfolio choice on any feasible set expressed in the shared quadratic convention. -/
theorem optimal_iff_isMinOn {S : Set (Ω → ℝ)} {x : Ω → ℝ} :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S ↔
      x ∈ S ∧ IsMinOn (fun z ↦ risk π γ z + (-mean π) z) S x := by
  simp only [Choice.mem_maximizers_ofUtility, isMaxOn_iff, isMinOn_iff, risk_add_neg_mean,
    neg_le_neg_iff]

/-- Exact change for any signed trade size. -/
theorem score_change (x d : Ω → ℝ) (t : ℝ) :
    score π γ (x + t • d) - score π γ x =
      t * marginal π γ x d - t ^ 2 * (γ / 2 * cov π d d) := by
  have h := (risk π γ).add_sub_add_eq (-mean π) x (x + t • d)
  rw [risk_add_neg_mean, risk_add_neg_mean, add_sub_cancel_left, slope_risk,
    map_smul, smul_eq_mul, QuadraticMap.map_smul, smul_eq_mul, risk_apply] at h
  linarith only [h]

/-- A nonpositive marginal on every feasible displacement suffices even for a
nonconvex feasible set. The exact second-order cost can only strengthen the test. -/
theorem optimal_of_marginal {S : Set (Ω → ℝ)} {x : Ω → ℝ} (hγ : 0 ≤ γ) (hx : x ∈ S)
    (h : ∀ y ∈ S, marginal π γ x (y - x) ≤ 0) :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S := by
  refine (optimal_iff_isMinOn π γ).2 ⟨hx, fun y hy ↦ ?_⟩
  have hs : -(0 : ℝ) ≤ (risk π γ).slope (-mean π) x (y - x) := by
    rw [slope_risk, neg_le_neg_iff]
    exact h y hy
  exact (le_add_of_nonneg_right (risk_nonneg π γ hγ (y - x))).trans
    ((QuadraticMap.add_le_add_of_le_slope hs).trans_eq (add_zero _))

/-- Along a feasible segment, a positive first-order gain would pay for a sufficiently
small trade. The step used here also works when the trade has zero variance. -/
theorem marginal_nonpos {S : Set (Ω → ℝ)} {x : Ω → ℝ} (hγ : 0 ≤ γ)
    (hx : x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    (d : Ω → ℝ) (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • d ∈ S) :
    marginal π γ x d ≤ 0 := by
  have hsub : segment ℝ x (x + d) ⊆ S := by
    rw [segment_eq_image', add_sub_cancel_left]
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht.1 ht.2
  have hmin := ((optimal_iff_isMinOn π γ).mp hx).2.of_subset hsub
  have hd := (QuadraticMap.isMinOn_add_iff (convex_segment x (x + d))
    (left_mem_segment ℝ x (x + d)) (fun _ _ ↦ risk_nonneg π γ hγ _)).mp hmin
      _ (right_mem_segment ℝ x (x + d))
  rwa [add_sub_cancel_left, slope_risk, neg_nonneg] at hd

/-- On a convex payoff set, the test is also necessary. -/
theorem optimal_iff {S : Set (Ω → ℝ)} (hγ : 0 ≤ γ) (hS : Convex ℝ S) (x : Ω → ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S ↔
      x ∈ S ∧ ∀ y ∈ S, marginal π γ x (y - x) ≤ 0 := by
  rw [optimal_iff_isMinOn]
  refine and_congr_right fun hx ↦ ?_
  rw [QuadraticMap.isMinOn_add_iff hS hx (fun _ _ ↦ risk_nonneg π γ hγ _)]
  simp only [slope_risk, neg_nonneg]

/-- Two optimal portfolios have identical payoffs in every positive-probability state
when risk aversion is strict. Their weights may differ, for example with duplicate assets. -/
theorem optimal_payoffs_eq {S : Set (Ω → ℝ)} (hγ : 0 < γ) (hS : Convex ℝ S)
    {x y : Ω → ℝ} (hx : x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    (hy : y ∈ Choice.maximizers (Preference.ofUtility (score π γ)) S)
    {w : Ω} (hw : 0 < π.pmf w) : x w = y w := by
  obtain ⟨hv, hm⟩ := (QuadraticMap.isMinOn_iff_of_isMinOn (risk_nonneg π γ hγ.le) hS hx.1
    ((optimal_iff_isMinOn π γ).mp hx).2 hy.1).mp ((optimal_iff_isMinOn π γ).mp hy).2
  rw [risk_apply, variance_eq] at hv
  have hzero := (mul_eq_zero.mp hv).resolve_left (half_pos hγ).ne'
  rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_inj] at hm
  have he : π.expect (y - x) = 0 := by
    change mean π (y - x) = 0
    rw [map_sub, hm, sub_self]
  rw [he] at hzero
  simp only [sub_zero, FinDist.expect_eq_sum, smul_eq_mul] at hzero
  have hw' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (π.nonneg i) (sq_nonneg ((y - x) i)))).mp hzero w (Finset.mem_univ w)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hw').resolve_left hw.ne'))).symm

end MathEconLibExamples.PortfolioAllocation
