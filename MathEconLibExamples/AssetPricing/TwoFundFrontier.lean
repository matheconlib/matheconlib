/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two-fund separation at fixed target means

Given two solved targets, recover a minimum-variance payoff at any target. A common
budget is represented by a baseline payoff plus a linear space of zero-cost trades.
Short sales are allowed. No inverse covariance matrix or full support is required.

See R. C. Merton (1972), *An Analytic Derivation of the Efficient Portfolio Frontier*,
JFQA 7(4), 1851–1872. Here both starting optima are supplied.
-/

@[expose] public section

namespace MathEconLibExamples.TwoFundFrontier

open MathEconLib MathEconLib.Preferences MathEconLib.Probability
open MathEconLibExamples.PortfolioAllocation

variable {Ω : Type*} [Fintype Ω] (π : FinDist Ω)
  (b : Ω → ℝ) (S : Submodule ℝ (Ω → ℝ))

/-- Attainable payoffs with the requested mean. -/
def slice (r : ℝ) : Set (Ω → ℝ) := {x | x - b ∈ S ∧ mean π x = r}

/-- At a fixed mean the score with coefficient two is that mean minus variance. -/
noncomputable def optimal (r : ℝ) : Set (Ω → ℝ) :=
  Choice.maximizers (Preference.ofUtility (score π 2)) (slice π b S r)

/-- Equivalent formulation directly in terms of variance. -/
theorem mem_optimal {r : ℝ} {x : Ω → ℝ} :
    x ∈ optimal π b S r ↔ x ∈ slice π b S r ∧
      ∀ y ∈ slice π b S r, cov π x x ≤ cov π y y := by
  unfold optimal
  rw [Choice.mem_maximizers_ofUtility]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have hs : score π 2 y ≤ score π 2 x := h hy
    unfold score at hs
    linarith only [hs, hx.2, hy.2]
  · change score π 2 y ≤ score π 2 x
    unfold score
    linarith only [h y hy, hx.2, hy.2]

/-- All mean-preserving trades are uncorrelated with a minimum-variance payoff. -/
theorem orthogonal {r : ℝ} {x z : Ω → ℝ} (hx : x ∈ optimal π b S r)
    (hz : z ∈ S) (hzero : mean π z = 0) : cov π x z = 0 := by
  have nonpos (d : Ω → ℝ) (hd : d ∈ S) (h : mean π d = 0) :
      marginal π 2 x d ≤ 0 := by
    refine marginal_nonpos π 2 (by norm_num) hx d fun t _ _ ↦ ⟨?_, ?_⟩
    · rw [add_sub_right_comm]
      exact S.add_mem hx.1.1 (S.smul_mem t hd)
    · rw [map_add, map_smul, h, smul_zero, add_zero, hx.1.2]
  have hl := nonpos (-z) (S.neg_mem hz) (by rw [map_neg, hzero, neg_zero])
  rw [map_neg, neg_nonpos] at hl
  have he : mean π z - 2 * cov π x z = 0 := le_antisymm (nonpos z hz hzero) hl
  linarith

/-- The second fund's weight can lie outside the unit interval. -/
noncomputable def blend (a c r : ℝ) (x y : Ω → ℝ) : Ω → ℝ :=
  x + ((r - a) / (c - a)) • (y - x)

variable {π b S} {a c : ℝ} {x y : Ω → ℝ}

/-- The affine weights preserve the budget and deliver the requested mean. -/
theorem blend_mem (hx : x ∈ optimal π b S a) (hy : y ∈ optimal π b S c)
    (hne : c ≠ a) (r : ℝ) : blend a c r x y ∈ slice π b S r := by
  have hd : y - x ∈ S := by simpa using S.sub_mem hy.1.1 hx.1.1
  unfold blend
  constructor
  · rw [add_sub_right_comm]
    exact S.add_mem hx.1.1 (S.smul_mem _ hd)
  · rw [map_add, map_smul, map_sub, hx.1.2, hy.1.2, smul_eq_mul,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne), add_sub_cancel]

/-- The variance penalty for any competing allocation is exactly the variance of
its residual relative to the two funds. -/
theorem variance_gap (hx : x ∈ optimal π b S a) (hy : y ∈ optimal π b S c)
    (hne : c ≠ a) {r : ℝ} {z : Ω → ℝ} (hz : z ∈ slice π b S r) :
    let w := blend a c r x y
    cov π z z - cov π w w = cov π (z - w) (z - w) := by
  intro w
  have hw : w ∈ slice π b S r := blend_mem hx hy hne r
  have hd : z - w ∈ S := by simpa using S.sub_mem hz.1 hw.1
  have hm : mean π (z - w) = 0 := by rw [map_sub, hz.2, hw.2, sub_self]
  have ho : cov π (z - w) w = 0 := by
    have h₁ := orthogonal π b S hx hd hm
    have h₂ := orthogonal π b S hy hd hm
    rw [cov_comm] at h₁ h₂
    change cov π (z - w) (x + ((r - a) / (c - a)) • (y - x)) = 0
    rw [map_add, map_smul, map_sub, h₁, h₂, sub_self, smul_zero, add_zero]
  rw [map_sub, ho, sub_zero, cov_comm π (z - w) z, map_sub]
  rw [cov_comm π (z - w) w, map_sub, cov_comm π w z] at ho
  linarith

/-- Two distinct solved targets suffice to attain every target. -/
theorem two_fund (hx : x ∈ optimal π b S a) (hy : y ∈ optimal π b S c)
    (hne : c ≠ a) (r : ℝ) : blend a c r x y ∈ optimal π b S r := by
  refine (mem_optimal π b S).2 ⟨blend_mem hx hy hne r, fun z hz ↦ ?_⟩
  rw [← sub_nonneg, variance_gap hx hy hne hz]
  exact variance_nonneg π _

/-- The frontier is a quadratic in the second fund's weight. -/
theorem frontier_variance (π : FinDist Ω) (a c r : ℝ) (x y : Ω → ℝ) :
    let t := (r - a) / (c - a)
    let w := blend a c r x y
    cov π w w = cov π x x + 2 * t * cov π x (y - x) + t ^ 2 * cov π (y - x) (y - x) := by
  intro t w
  change cov π (x + t • (y - x)) (x + t • (y - x)) = _
  rw [map_add, map_smul, cov_comm π _ x, cov_comm π _ (y - x),
    map_add, map_smul, map_add, map_smul, cov_comm π (y - x) x]
  simp only [smul_eq_mul]
  ring

/-- Every optimizer agrees with the two-fund payoff on the support, even if
redundant assets give multiple ways to hold it. -/
theorem two_fund_on_support (hx : x ∈ optimal π b S a) (hy : y ∈ optimal π b S c)
    (hne : c ≠ a) {r : ℝ} {z : Ω → ℝ} (hz : z ∈ optimal π b S r)
    {i : Ω} (hi : 0 < π.pmf i) : z i = blend a c r x y i := by
  let w := blend a c r x y
  have hw : w ∈ optimal π b S r := two_fund hx hy hne r
  have hv : cov π z z = cov π w w :=
    le_antisymm (((mem_optimal π b S).mp hz).2 w hw.1)
      (((mem_optimal π b S).mp hw).2 z hz.1)
  have hgap : cov π z z - cov π w w = π.variance (z - w) :=
    variance_gap hx hy hne hz.1
  rw [hv, sub_self] at hgap
  have hmean : π.expect (z - w) = 0 := by
    change mean π (z - w) = 0
    rw [map_sub, hz.1.2, hw.1.2, sub_self]
  have hsupport : i ∈ π.support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact sub_eq_zero.mp (((π.variance_eq_zero_iff _).mp hgap.symm i hsupport).trans hmean)

/-- With long-only holdings in two funds of means one and two, target three
requires a negative first weight. Extrapolation needs unrestricted trades. -/
theorem long_only_boundary :
    (3 - 1 : ℝ) / (2 - 1) = 2 ∧
      ¬ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s + 2 * t = 3 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨s, t, hs, _, h, h'⟩
  linarith

end MathEconLibExamples.TwoFundFrontier
