/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Shannon information and endogenous action weights

The prior is a law on payoff states. The policy assigns a lottery to each state.
Utilities are payoffs divided by a positive information price. The information
cost is in nats. Zero unconditional choice probabilities are allowed.

## References

Filip Matějka and Alisdair McKay (2015), *Rational Inattention to Discrete Choices:
A New Foundation for the Multinomial Logit Model*, American Economic Review 105(1), 272–298.
[DOI](https://doi.org/10.1257/aer.20130047). See Theorem 1 and Lemma 2 in the
[author version](https://home.cerge-ei.cz/matejka/logit_fm_am.pdf). We take finite payoff states.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]

/-- Real-valued KL expression. Use it as divergence only under support domination.
Zero-prior states drop out of the information integral. -/
def kl (r s : FinDist J) : ℝ :=
  ∑ j, r.pmf j * (Real.log (r.pmf j) - Real.log (s.pmf j))

/-- Mutual information between the payoff state and the chosen action, in nats. -/
def information (μ : FinDist Ω) (p : Ω → FinDist J) : ℝ :=
  μ.expect fun ω ↦ kl (p ω) (μ.finMixture p)

/-- Expected payoff in units of the information price, less mutual information. -/
def net (μ : FinDist Ω) (u : Ω → J → ℝ) (p : Ω → FinDist J) : ℝ :=
  (μ.expect fun ω ↦ (p ω).expect (u ω)) - information μ p

/-- Exponential payoff averaged under the proposed unconditional action weights. -/
def partition (m : FinDist J) (v : J → ℝ) : ℝ :=
  ∑ j, m.pmf j * Real.exp (v j)

/-- A probability distribution assigns positive mass to at least one action. -/
theorem partition_pos (m : FinDist J) (v : J → ℝ) : 0 < partition m v := by
  obtain ⟨j, hj⟩ := m.exists_pmf_pos
  exact lt_of_lt_of_le (mul_pos hj (Real.exp_pos _))
    (Finset.single_le_sum (f := fun i ↦ m.pmf i * Real.exp (v i))
      (fun i _ ↦ mul_nonneg (m.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ j))

/-- Exponential tilt of the action weights by one vector of normalized payoffs. -/
def tilt (m : FinDist J) (v : J → ℝ) : FinDist J :=
  ⟨fun j ↦ m.pmf j * Real.exp (v j) / partition m v,
    fun j ↦ div_nonneg (mul_nonneg (m.nonneg j) (Real.exp_pos _).le) (partition_pos m v).le,
    by rw [← Finset.sum_div]; exact div_self (partition_pos m v).ne'⟩

/-- Conditional logit policy with common weights and state-dependent payoffs. -/
def policy (m : FinDist J) (u : Ω → J → ℝ) (ω : Ω) : FinDist J :=
  tilt m (u ω)

/-- Expected log partition, the reduced objective on the closed simplex of action weights. -/
def criterion (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J) : ℝ :=
  μ.expect fun ω ↦ Real.log (partition m (u ω))

/-- Expected exponential payoff relative to the partition. Subtract one to get the directional
derivative toward the pure action. -/
def score (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J) (j : J) : ℝ :=
  μ.expect fun ω ↦ Real.exp (u ω j) / partition m (u ω)

/-- Every action passes the marginal test, including actions assigned zero probability. -/
def Certified (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J) : Prop :=
  ∀ j, score μ u m j ≤ 1

/-- Global optimality among all state-dependent direct choice rules, at unit information price. -/
def Optimal (μ : FinDist Ω) (u : Ω → J → ℝ) (p : Ω → FinDist J) : Prop :=
  ∀ r, net μ u r ≤ net μ u p

end MathEconLib.Choice.RI
