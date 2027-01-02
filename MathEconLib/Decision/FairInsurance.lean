/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.RiskAversion

/-!
# Full insurance at a fair premium

An agent with initial wealth `w` buys a fraction `c` of coverage for a finite
loss `L` at the actuarially fair premium `c * E[L]`. Every coverage fraction
has the same expected final wealth. Full insurance makes final wealth
constant, so finite Jensen's inequality gives its optimality for a concave
utility defined on a domain containing the positive-probability wealth
outcomes. The inequality need not be strict.

The proofs use the existing `FinDist` expectation and risk-aversion API. The
algebraic identities do not require the loss function to be nonnegative.

## References

David M. Kreps (2013), *Microeconomic Foundations I: Choice and Competitive
Markets*, Princeton University Press, Proposition 6.17(a), pp. 138–140.
The LeanMicroeconomics contributors formalized
the binary-loss case in `UtilityForMoney.Insurance`; this proof does not
adapt that code.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Decision

variable {α : Type*} [Fintype α]

/-- Wealth after a loss and the fair premium for coverage fraction `c`. -/
noncomputable def fairInsuranceWealth (d : FinDist α) (L : α → ℝ) (w c : ℝ) (a : α) : ℝ :=
  w - (1 - c) * L a - c * d.expect L

/-- Fairly priced coverage preserves expected final wealth. -/
theorem expect_fairInsuranceWealth (d : FinDist α) (L : α → ℝ) (w c : ℝ) :
    d.expect (fairInsuranceWealth d L w c) = w - d.expect L := by
  have h₁ : fairInsuranceWealth d L w c =
      (fun a ↦ (w - c * d.expect L) + (-(1 - c)) * L a) := by
    funext a
    unfold fairInsuranceWealth
    ring
  have h₂ : d.expect (fun a ↦ (-(1 - c)) * L a) = (-(1 - c)) * d.expect L := by
    change d.expect ((-(1 - c)) • L) = (-(1 - c)) • d.expect L
    exact d.expect_smul (-(1 - c)) L
  rw [h₁, d.expect_const_add, h₂]
  ring

/-- Under full insurance final wealth is the certain amount `w - E[L]`. -/
@[simp] theorem fairInsuranceWealth_full (d : FinDist α) (L : α → ℝ) (w : ℝ) (a : α) :
    fairInsuranceWealth d L w 1 a = w - d.expect L := by
  simp [fairInsuranceWealth]

/-- At a fair premium, full insurance weakly maximizes expected concave
utility among coverage fractions whose wealth outcomes lie in the
utility domain at every positive-probability atom. -/
theorem expect_utility_le_fullInsurance (d : FinDist α) (L : α → ℝ) (w : ℝ)
    (c : unitInterval) {I : Set ℝ} {u : ℝ → ℝ} (hu : ConcaveOn ℝ I u)
    (hI : ∀ a, 0 < d.pmf a → fairInsuranceWealth d L w c a ∈ I) :
    d.expect (u ∘ fairInsuranceWealth d L w c) ≤
      d.expect (u ∘ fairInsuranceWealth d L w 1) := by
  calc
    d.expect (u ∘ fairInsuranceWealth d L w c) ≤
        u (d.expect (fairInsuranceWealth d L w c)) :=
      (lotteryRiskAverse_of_concaveOn hu).expect_comp_le d _ hI
    _ = d.expect (u ∘ fairInsuranceWealth d L w 1) := by
      rw [expect_fairInsuranceWealth]
      simp only [Function.comp_def, fairInsuranceWealth_full, FinDist.expect_const]

end MathEconLib.Decision
