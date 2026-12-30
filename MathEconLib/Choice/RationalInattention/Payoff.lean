/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Optimality

/-!
# Payoff units, a certified stopping rule and observed shares

Given a candidate marginal, `shares_iff` tests rationalizability. For an approximate
candidate, `payoff_error` bounds the loss of the induced policy in the original units.
Both tests require score bounds over the whole menu.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable (μ : FinDist Ω) (v : Ω → J → ℝ) (κ : ℝ)

/-- Normalize payoffs by the information price. The payoff results require a positive price. -/
def scaled (w : Ω → J → ℝ) (κ : ℝ) : Ω → J → ℝ := fun ω j ↦ w ω j / κ

/-- Expected gross payoff less the monetary cost of information at price `κ` per nat. -/
def payoff (p : Ω → FinDist J) : ℝ :=
  (μ.expect fun ω ↦ (p ω).expect (v ω)) - κ * information μ p

/-- Convert normalized net utility to the original payoff units. -/
theorem payoff_eq (hκ : 0 < κ) (p : Ω → FinDist J) :
    payoff μ v κ p = κ * net μ (scaled v κ) p := by
  simp only [payoff, net, mul_sub, FinDist.expect_eq_sum, smul_eq_mul, scaled, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- Positive rescaling preserves the set of optimal rules. -/
theorem payoff_optimal_iff (hκ : 0 < κ) (p : Ω → FinDist J) :
    (∀ r, payoff μ v κ r ≤ payoff μ v κ p) ↔
      Optimal μ (scaled v κ) p := by
  simp only [payoff_eq μ v κ hκ, mul_le_mul_iff_right₀ hκ, Optimal]

/-- Absolute payoff guarantee from checking every action, even unused ones. -/
theorem payoff_error (hκ : 0 < κ) (m : FinDist J) (δ : ℝ)
    (h : ∀ j, score μ (scaled v κ) m j ≤ 1 + δ) (r : Ω → FinDist J) :
    payoff μ v κ r - payoff μ v κ (policy m (scaled v κ)) ≤ κ * δ := by
  rw [payoff_eq μ v κ hκ, payoff_eq μ v κ hκ, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (policy_error_bound μ _ m δ h r) hκ.le

/-- The observed marginal may be supported by at least one optimal policy. -/
def RationalizesShares (u : Ω → J → ℝ) (s : FinDist J) : Prop :=
  ∃ p, Optimal μ u p ∧ μ.finMixture p = s

/-- A target marginal comes from an optimal rule exactly when every action passes the score
test. -/
theorem shares_iff (u : Ω → J → ℝ) (s : FinDist J) :
    RationalizesShares μ u s ↔ Certified μ u s := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ((optimal_iff μ u p).mp hp).2
  · intro hc
    exact ⟨_, policy_optimal μ u s hc, ((certified_iff_fixed_and_entry μ u s).mp hc).1⟩

end MathEconLib.Choice.RI
