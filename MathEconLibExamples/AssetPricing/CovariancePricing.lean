/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.PortfolioAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Covariance pricing from mean–variance demand and clearing

Work in units of the safe asset. The common linear space S consists of excess payoffs
after financing at the safe rate. Agents can borrow, lend and short without constraints.
Their beliefs agree, their risk aversions may differ, and market supply is an aggregate
excess payoff. An investor's wealth-independent safe component is omitted.

This is a conditional pricing implication, with neither equilibrium existence nor
uniqueness of asset holdings assumed as a conclusion. No market variance is cancelled.
See [Sharpe (1964)](https://doi.org/10.1111/j.1540-6261.1964.tb02865.x).
-/

@[expose] public section

namespace MathEconLibExamples.PortfolioAllocation

open MathEconLib MathEconLib.Preferences MathEconLib.Probability

variable {Ω I : Type*} [Fintype Ω] (π : FinDist Ω)

/-- Unrestricted excess-payoff demand is optimal exactly when every marketed
direction has zero marginal gain. -/
theorem demand_iff (S : Submodule ℝ (Ω → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ) (x : Ω → ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (score π γ)) (S : Set (Ω → ℝ)) ↔
      x ∈ S ∧ ∀ d ∈ S, mean π d = γ * cov π x d := by
  constructor
  · intro hx
    refine ⟨hx.1, fun d hd ↦ ?_⟩
    have nonpos (z : Ω → ℝ) (hz : z ∈ S) : marginal π γ x z ≤ 0 :=
      marginal_nonpos π γ hγ hx z fun t _ _ ↦ S.add_mem hx.1 (S.smul_mem t hz)
    have h := nonpos (-d) (S.neg_mem hd)
    rw [map_neg, neg_nonpos] at h
    exact sub_eq_zero.mp (le_antisymm (nonpos d hd) h)
  · rintro ⟨hx, h⟩
    refine optimal_of_marginal π γ hγ hx fun y hy ↦ ?_
    exact (sub_eq_zero.mpr (h _ (S.sub_mem hy hx))).le

variable [Fintype I] {S : Submodule ℝ (Ω → ℝ)} {γ : I → ℝ}
  {x : I → Ω → ℝ} {m : Ω → ℝ}

/-- Aggregate risk tolerance times the expected excess payoff is its covariance
with market supply. This identity remains informative even at zero market variance. -/
theorem clearing_price (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) {d : Ω → ℝ} (hd : d ∈ S) :
    (∑ i, (γ i)⁻¹) * mean π d = cov π m d := by
  rw [← clear, cov_comm, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [((demand_iff π S (hγ i).le _).mp (hopt i)).2 d hd, inv_mul_cancel_left₀ (hγ i).ne',
    cov_comm]

/-- CAPM in cross-multiplied form. Only a nonempty investor population and positive
individual risk aversions are needed to cancel aggregate risk tolerance. -/
theorem capm [Nonempty I] (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) {d : Ω → ℝ} (hd : d ∈ S) :
    mean π d * cov π m m = mean π m * cov π m d := by
  have hm : m ∈ S := clear ▸ S.sum_mem fun i _ ↦ (hopt i).1
  have ht : 0 < ∑ i, (γ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hγ i)) Finset.univ_nonempty
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc, ← mul_assoc, clearing_price π hγ hopt clear hd,
    clearing_price π hγ hopt clear hm, mul_comm]

/-- The stronger aggregate identity rules out an expected premium on any marketed
trade with zero market covariance, including when the market payoff is identically zero. -/
theorem zero_covariance [Nonempty I] (hγ : ∀ i, 0 < γ i)
    (hopt : ∀ i, x i ∈ Choice.maximizers
      (Preference.ofUtility (score π (γ i))) (S : Set (Ω → ℝ)))
    (clear : ∑ i, x i = m) {d : Ω → ℝ} (hd : d ∈ S) (hz : cov π m d = 0) :
    mean π d = 0 := by
  have ht : 0 < ∑ i, (γ i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hγ i)) Finset.univ_nonempty
  exact (mul_eq_zero.mp ((clearing_price π hγ hopt clear hd).trans hz)).resolve_left ht.ne'

/-- A binding position limit matters. If only nonpositive positions in a sure unit
payoff are feasible, zero is optimal despite the positive marginal gain from buying. -/
theorem binding_limit :
    let one : Ω → ℝ := fun _ ↦ 1
    (0 : Ω → ℝ) ∈ Choice.maximizers (Preference.ofUtility (score π 1))
        {y | ∃ t : ℝ, t ≤ 0 ∧ y = t • one} ∧
      marginal π 1 0 one = 1 := by
  intro one
  have h : marginal π 1 0 one = 1 := by
    change mean π one - 1 * cov π 0 one = 1
    rw [cov_comm, map_zero, mul_zero, sub_zero]
    exact π.expect_const 1
  refine ⟨optimal_of_marginal π 1 zero_le_one ⟨0, le_rfl, (zero_smul ℝ one).symm⟩ ?_, h⟩
  rintro y ⟨t, ht, rfl⟩
  rwa [sub_zero, map_smul, smul_eq_mul, h, mul_one]

end MathEconLibExamples.PortfolioAllocation
