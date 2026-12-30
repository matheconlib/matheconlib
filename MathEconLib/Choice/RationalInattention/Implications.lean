/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Revealed
public import MathEconLib.Choice.RationalInattention.Signals

/-!
# Shannon optimality implies the revealed-attention inequalities

A common prior and unit information price give a single Shannon cost to each
observed experiment. Deterministic signal reassignments are admissible signal
strategies. Consequently direct optimality supplies the revealed rationalization,
including ties and recommendations of zero probability.

## References

Filip Matějka and Alisdair McKay (2015), *Rational Inattention to Discrete Choices:
A New Foundation for the Multinomial Logit Model*, American Economic Review 105(1), 272–298.
[DOI](https://doi.org/10.1257/aer.20130047). See Theorem 1 and Lemma 2 in the
[author version](https://home.cerge-ei.cz/matejka/logit_fm_am.pdf). We take finite payoff states.

Andrew Caplin and Mark Dean (2015), *Revealed Preference, Rational Inattention, and Costly
Information Acquisition*, American Economic Review 105(7), 2183–2203.
[DOI](https://doi.org/10.1257/aer.20140117). We use one prior and a common feasible action set.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J T : Type*} [Fintype Ω] [Fintype J]

private theorem reassigned_eq_expect [DecidableEq J]
    (μ : FinDist Ω) (u : T → Ω → J → ℝ) (p : T → Ω → FinDist J)
    (t s : T) (r : J → J) :
    Revealed.reassignedPayoff μ u p t s r =
      μ.expect (fun ω ↦ ((p s ω).finMixture (fun j ↦ FinDist.pure (r j))).expect (u t ω)) := by
  simp_rw [FinDist.expect_finMixture, FinDist.expect_pure]
  simp only [Revealed.reassignedPayoff, Revealed.signalPayoff,
    FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

/-- Shannon costs rationalize every observed experiment and its deterministic reassignments. -/
theorem optimal_rationalizes_shannon
    (μ : FinDist Ω) (u : T → Ω → J → ℝ) (p : T → Ω → FinDist J)
    (hp : ∀ t, Optimal μ (u t) (p t)) :
    Revealed.Rationalizes μ u p (fun s ↦ information μ (p s)) := by
  classical
  intro t s r
  rw [reassigned_eq_expect, Revealed.observedPayoff_eq_expect]
  exact optimal_dominates_signals μ (u t) (p t) (hp t) (p s)
    (fun j ↦ FinDist.pure (r j))

/-- Common-prior Shannon-optimal observations satisfy both revealed-attention tests. -/
theorem optimal_nias_niac
    (μ : FinDist Ω) (u : T → Ω → J → ℝ) (p : T → Ω → FinDist J)
    (hp : ∀ t, Optimal μ (u t) (p t)) :
    Revealed.NIAS μ u p ∧ Revealed.NIAC μ u p :=
  (Revealed.exists_rationalizes_iff μ u p).mp
    ⟨fun s ↦ information μ (p s), optimal_rationalizes_shannon μ u p hp⟩

end MathEconLib.Choice.RI
