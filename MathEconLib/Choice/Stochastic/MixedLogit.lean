/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit.Population
public import MathEconLib.Choice.Stochastic.MixedLogit.Recovery

/-!
# Recovering utilities from mixed-logit shares

Fix a probability law of tastes and measurable, real-valued shifts on one finite menu.
In units of the logit scale, `existsUnique_utility` recovers the common utilities of every
strictly positive distribution after any one offered option is normalized to zero.

This is a mixed-logit instance of the utility recovery question in Norets and Takahashi
(2013), Theorem 1 and Corollary 1. The argument here
works on the closed simplex of relative attractions. Face preservation gives existence
by a fixed point. Strict group substitution gives uniqueness. No moments of the taste
shifts are needed. Recovery is conditional on the taste specification. Identifying the
taste parameters from several markets requires additional restrictions.

## References

Andriy Norets and Satoru Takahashi (2013), *On the surjectivity of the mapping between
utilities and choice probabilities*, Quantitative Economics 4, 149–155.
[DOI: 10.3982/QE252](https://doi.org/10.3982/QE252).
-/

@[expose] public section

namespace MathEconLib.Choice.Stochastic.MixedLogit

open MeasureTheory MathEconLib.Probability

variable {J : Type*} [Fintype J] {T : Type*}

/-- Conditional probability of choosing `j` for taste type `t`, at unit logit scale. -/
noncomputable def conditionalShare (v : T → J → ℝ) (u : J → ℝ) (t : T) (j : J) : ℝ :=
  Real.exp (u j + v t j) / ∑ k, Real.exp (u k + v t k)

/-- A common additive utility shift cancels in the logit ratio. -/
theorem conditionalShare_add_const (v : T → J → ℝ) (u : J → ℝ) (c : ℝ) (t : T) (j : J) :
    conditionalShare v (fun k ↦ u k + c) t j = conditionalShare v u t j := by
  have h (k : J) : Real.exp (u k + c + v t k) = Real.exp c * Real.exp (u k + v t k) := by
    rw [add_comm (u k) c, add_assoc, Real.exp_add c]
  simp only [conditionalShare, h, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero c)]

variable [MeasurableSpace T]

/-- Integrals of the conditional probabilities against any measure.
For a probability law and almost-everywhere measurable taste shifts, these form population
shares on a nonempty menu; see `share_mem_simplex`. -/
noncomputable def share (μ : Measure T) (v : T → J → ℝ) (u : J → ℝ) (j : J) : ℝ :=
  ∫ t, conditionalShare v u t j ∂μ

/-- Utilities are observationally equivalent under a common additive shift. -/
theorem share_add_const (μ : Measure T) (v : T → J → ℝ) (u : J → ℝ) (c : ℝ) :
    share μ v (fun k ↦ u k + c) = share μ v u := by
  funext j
  simp only [share, conditionalShare_add_const]

/-- Bridge from the integral to the continuous map on the closed simplex. -/
theorem share_eq (μ : Measure T) (v : T → J → ℝ) (u : J → ℝ) :
    share μ v u = mixedShare μ v (attraction u) :=
  funext fun j ↦ (mixedShare_attraction μ v u j).symm

/-- With an offered product and a probability law, the shares form a distribution. -/
theorem share_mem_simplex [Nonempty J] (μ : Measure T) [IsProbabilityMeasure μ]
    (v : T → J → ℝ) (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ) (u : J → ℝ) :
    share μ v u ∈ simplex J := by
  rw [share_eq]
  exact (mixedShare_shareSystem μ v hv).maps (attraction_mem_simplex u)

/-- Every positive share vector has exactly one common utility vector with `u o = 0`.
The reference option `o` can be any element of the menu. -/
theorem existsUnique_utility (μ : Measure T) [IsProbabilityMeasure μ]
    (v : T → J → ℝ) (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ)
    (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j) :
    ∃! u, u o = 0 ∧ share μ v u = s.pmf := by
  have hF := mixedShare_shareSystem μ v hv
  simp only [share_eq]
  exact lift_inverse o (mixedShare μ v) s.pmf hs hF
    (hF.existsUnique_inverse (mixedShare_gains μ v hv) s.pmf s.property)

end MathEconLib.Choice.Stochastic.MixedLogit
