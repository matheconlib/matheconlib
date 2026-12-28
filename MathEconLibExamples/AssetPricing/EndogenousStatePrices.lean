/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.CovariancePricing
import Mathlib.Tactic.FieldSimp

/-!
# Endogenous mean–variance state prices

A gross market payoff M and positive aggregate risk tolerance T determine a
linear price functional in units of the safe asset. Financing a gross payoff
subtracts its unit-safe-asset price. We derive the affine stochastic discount
factor from individual optimality and clearing, rather than assuming it.

In a complete finite payoff space, every state claim can be financed at the
constructed price. The price need not be positive: mean–variance preferences
can display satiation. A nonnegative affine density is the exact criterion
for nonnegative prices of all nonnegative claims on the positive-mass support.

See Sharpe (1964), *Capital Asset Prices: A Theory of Market Equilibrium under
Conditions of Risk*, https://doi.org/10.1111/j.1540-6261.1964.tb02865.x.
This is a worked payoff-space application, not a duplicate asset-market carrier.
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib MathEconLib.Preferences MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)

private theorem cov_const_right (x : Ω → ℝ) (c : ℝ) :
    cov π x (fun _ ↦ c) = 0 := by
  change mean π (x * (fun _ ↦ c)) - mean π x * mean π (fun _ ↦ c) = 0
  have h : x * (fun _ ↦ c) = c • x := by
    funext w
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h, map_smul, smul_eq_mul, show mean π (fun _ ↦ c) = c from π.expect_const c]
  ring

/-- The price of a gross payoff, in units of the risk-free asset. -/
noncomputable def equilibriumPrice (T : ℝ) (M : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  mean π - T⁻¹ • cov π M

/-- Financing subtracts the price as a constant payoff. -/
noncomputable def financed (T : ℝ) (M f : Ω → ℝ) : Ω → ℝ :=
  f - fun _ ↦ equilibriumPrice π T M f

/-- The affine state-price density relative to the common probability law. -/
noncomputable def affineDensity (T : ℝ) (M : Ω → ℝ) (w : Ω) : ℝ :=
  1 - (M w - mean π M) / T

theorem equilibriumPrice_const (T : ℝ) (M : Ω → ℝ) (c : ℝ) :
    equilibriumPrice π T M (fun _ ↦ c) = c := by
  change mean π (fun _ ↦ c) - T⁻¹ * cov π M (fun _ ↦ c) = c
  rw [cov_const_right, mul_zero, sub_zero]
  exact π.expect_const c

/-- Every gross payoff has a zero-price financed version. -/
theorem financed_price_zero (T : ℝ) (M f : Ω → ℝ) :
    equilibriumPrice π T M (financed π T M f) = 0 := by
  rw [financed, map_sub, equilibriumPrice_const, sub_self]

private theorem cov_financed_left (T : ℝ) (M f d : Ω → ℝ) :
    cov π (financed π T M f) d = cov π f d := by
  rw [cov_comm π (financed π T M f) d, financed, map_sub, cov_const_right, sub_zero,
    cov_comm π d f]

/-- The affine discount factor is a representation of the price functional. -/
theorem equilibriumPrice_expect_density (T : ℝ) (M f : Ω → ℝ) :
    equilibriumPrice π T M f = π.expect (fun w ↦ affineDensity π T M w * f w) := by
  have h : (fun w ↦ affineDensity π T M w * f w) =
      f - T⁻¹ • (M * f - (mean π M) • f) := by
    funext w
    simp only [affineDensity, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      div_eq_mul_inv]
    ring
  rw [h]
  change mean π f - T⁻¹ * cov π M f = mean π _
  rw [map_sub, map_smul, map_sub, map_smul]
  simp only [smul_eq_mul]
  rfl

/-- The safe asset fixes the density normalization. -/
theorem affineDensity_mean (T : ℝ) (M : Ω → ℝ) :
    π.expect (affineDensity π T M) = 1 := by
  have h := equilibriumPrice_expect_density π T M (fun _ ↦ (1 : ℝ))
  rw [equilibriumPrice_const] at h
  simpa only [mul_one] using h.symm

/-- Clearing identifies the price of any gross payoff whose financed trade is
marketed. No positive-variance premise and no covariance inverse are needed. -/
theorem price_from_clearing {I : Type*} [Fintype I] [Nonempty I]
    {S : Submodule ℝ (Ω → ℝ)} {γ : I → ℝ} {x : I → Ω → ℝ} {m : Ω → ℝ}
    (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) (M f : Ω → ℝ) (c cM : ℝ)
    (hm : m = M - fun _ ↦ cM) (hd : (f - fun _ ↦ c) ∈ S) :
    c = equilibriumPrice π (∑ i, (γ i)⁻¹) M f := by
  have hT : 0 < ∑ i, (γ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hγ i)) Finset.univ_nonempty
  have h := clearing_price π hγ hopt clear hd
  have hc : cov π m (f - fun _ ↦ c) = cov π M f := by
    rw [hm, cov_comm π _ _, map_sub, cov_const_right, sub_zero, cov_comm π _ _,
      map_sub, cov_const_right, sub_zero]
  rw [hc, map_sub, show mean π (fun _ ↦ c) = c from π.expect_const c] at h
  change c = mean π f - (∑ i, (γ i)⁻¹)⁻¹ * cov π M f
  have h' := congrArg (fun t : ℝ ↦ (∑ i, (γ i)⁻¹)⁻¹ * t) h
  rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at h'
  linarith only [h']

/-- A positive risk tolerance gives the sharp pointwise sign cutoff. -/
theorem affineDensity_nonneg_iff {T : ℝ} (hT : 0 < T) (M : Ω → ℝ) (w : Ω) :
    0 ≤ affineDensity π T M w ↔ M w - mean π M ≤ T := by
  rw [affineDensity, sub_nonneg, div_le_one hT]

theorem affineDensity_pos_iff {T : ℝ} (hT : 0 < T) (M : Ω → ℝ) (w : Ω) :
    0 < affineDensity π T M w ↔ M w - mean π M < T := by
  rw [affineDensity, sub_pos, div_lt_one hT]

/-- Nonnegative density on the support certifies nonnegative prices of all
nonnegative supported claims, even with zero-probability states. -/
theorem equilibriumPrice_nonneg_of_support {T : ℝ} {M f : Ω → ℝ}
    (hM : ∀ w, 0 < π.pmf w → 0 ≤ affineDensity π T M w)
    (hf : ∀ w, 0 < π.pmf w → 0 ≤ f w) :
    0 ≤ equilibriumPrice π T M f := by
  rw [equilibriumPrice_expect_density]
  have h := π.expect_mono_of_support (fun _ ↦ (0 : ℝ))
    (fun w ↦ affineDensity π T M w * f w) (fun w hw ↦
      mul_nonneg (hM w (Finset.mem_filter.mp hw).2) (hf w (Finset.mem_filter.mp hw).2))
  rwa [π.expect_const] at h

/-- A state claim is priced by its probability times the affine density. -/
theorem equilibriumPrice_singleton [DecidableEq Ω] (T : ℝ) (M : Ω → ℝ) (w : Ω) :
    equilibriumPrice π T M (fun v ↦ if v = w then 1 else 0) =
      π.pmf w * affineDensity π T M w := by
  rw [equilibriumPrice_expect_density, π.expect_eq_sum]
  simp only [smul_eq_mul]
  calc
    _ = ∑ v : Ω, if v = w then π.pmf w * affineDensity π T M w else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v = w
      · subst v
        simp
      · simp [h]
    _ = _ := by simp

/-- In a complete claim space the density sign condition is necessary as well
as sufficient. Null states impose no restriction on the density. -/
theorem equilibriumPrice_nonneg_iff {T : ℝ} {M : Ω → ℝ} :
    (∀ f : Ω → ℝ, (∀ w, 0 < π.pmf w → 0 ≤ f w) →
      0 ≤ equilibriumPrice π T M f) ↔
      ∀ w, 0 < π.pmf w → 0 ≤ affineDensity π T M w := by
  classical
  constructor
  · intro h w hw
    have h' := h (fun v ↦ if v = w then 1 else 0) (fun v _ ↦ by split <;> norm_num)
    rw [equilibriumPrice_singleton] at h'
    by_contra! hn
    exact (not_lt_of_ge h') (mul_neg_of_pos_of_neg hw hn)
  · intro h f hf
    exact equilibriumPrice_nonneg_of_support π h hf

/-- Construct clearing optimal allocations for the complete financed payoff space.
This is an existence result for payoff-space prices, not an asset-holdings model.
It does not assert absence of arbitrage, which requires a separate positivity test. -/
theorem endogenous_clearing {I : Type*} [Fintype I] [Nonempty I]
    (γ : I → ℝ) (hγ : ∀ i, 0 < γ i) (M : Ω → ℝ) :
    let T := ∑ i, (γ i)⁻¹
    let S := (equilibriumPrice π T M).ker
    let m := financed π T M M
    ∃ x : I → Ω → ℝ,
      (∀ i, x i ∈ Choice.maximizers
        (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ))) ∧
      ∑ i, x i = m := by
  dsimp only
  let T : ℝ := ∑ i, (γ i)⁻¹
  let S := (equilibriumPrice π T M).ker
  let m := financed π T M M
  have hT : 0 < T := Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hγ i)) Finset.univ_nonempty
  have hm : m ∈ S := financed_price_zero π T M M
  have hM (d : Ω → ℝ) (hd : d ∈ S) : T * mean π d = cov π M d := by
    have h : mean π d - T⁻¹ * cov π M d = 0 := hd
    rw [sub_eq_zero] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  change ∃ x : I → Ω → ℝ, (∀ i, x i ∈ Choice.maximizers
    (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ))) ∧ ∑ i, x i = m
  refine ⟨fun i ↦ ((γ i)⁻¹ / T) • m, fun i ↦
    (demand_iff π S (hγ i).le _).2 ⟨S.smul_mem _ hm, fun d hd ↦ ?_⟩, ?_⟩
  · rw [cov_comm π _ d, map_smul, smul_eq_mul, cov_comm π d m,
      show cov π m d = cov π M d from cov_financed_left π T M M d, ← hM d hd]
    field_simp [hT.ne', (hγ i).ne']
  · rw [← Finset.sum_smul]
    have he : (∑ i, (γ i)⁻¹ / T) = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hT.ne'
    rw [he, one_smul]

end MathEconLibExamples.PortfolioAllocation
