/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Aggregation
public import MathEconLibExamples.PoliticalEconomy.ReplyComparisons
public import MathEconLibExamples.PoliticalEconomy.Targeting
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Tactic.NormNum

/-!
# An interior equilibrium with uniform costs

Let the two groups have equal population and voting weights and mean incomes four
and two. The in-group has uniform income on [2,6]. At a fabrication probability of
one half, half the recipients check. Among the rest, voters with income between 5/2
and 3 switch sides. This attracts 1/32 of all votes, enough to make exactly half the
candidate types fabricate. With a countercampaign the frequency falls to one quarter.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86.
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
These illustrative parameters exercise Propositions 1–5.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution Set

namespace MathEconLibExamples.Hatred.UniformElection

/-- Uniform search and campaign costs, both on the unit interval. -/
def election : Election where
  q := 1 / 3
  r := 1
  damage := 1
  mean := 3
  base := 1
  weight := 1 / 2
  price := 1 / 16
  income := uniformInterval 2 6 (by norm_num)
  search := uniformInterval 0 1 (by norm_num)
  cost := uniformInterval 0 1 (by norm_num)

private lemma regular : election.Regular := by
  constructor <;> norm_num [election, mem_Ioc]

/-- Protection lowers damage from six to two. Checking is worthwhile below 1/2. -/
theorem checks (cost : ℝ) :
    cost + (1 / 2) * min (1 + 2) 6 + (1 - 1 / 2) * min 1 0 <
      min (1 + (1 / 2) * 2) ((1 / 2) * 6) ↔ cost < 1 / 2 := by
  have h := search_iff (1 / 3) (1 / 2) 1 6 2 cost (by norm_num)
    (by norm_num [posterior]) (by norm_num)
  norm_num [searchCutoff, posterior] at h ⊢
  exact h

/-- The vote gain is one half times one half times one eighth. -/
theorem votes : election.gain (1 / 2) = 1 / 32 := by
  norm_num [Election.gain, Election.accepts, Election.threshold, election, probBelow,
    searchCutoff, posterior]
  rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
    uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
    uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
  norm_num

/-- The campaign cutoff is 1/2 and reproduces voters' conjecture. -/
theorem equilibrium_iff (f : ℝ) : election.Equilibrium f ↔ f = 1 / 2 := by
  have he : election.Equilibrium (1 / 2) := by
    refine ⟨by norm_num [mem_Icc], ?_⟩
    rw [Election.response, Election.cutoff, votes, probBelow]
    norm_num [election]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  exact ⟨fun hf ↦ election.unique regular hf he, fun h ↦ h.symm ▸ he⟩

/-- At the baseline belief, raising the targeted tax ratio reduces the fraction
of in-group incomes between the two voting cutoffs. Both cutoffs are interior.
Use the price-theory derivative of the uniform CDF at each cutoff. -/
theorem targeting_derivative :
    HasDerivAt (fun t ↦ election.income.probBelow (election.targeted 1 t).mean -
      election.income.probBelow ((election.targeted 1 t).threshold (1 / 2))) (-(1 / 8)) 0 := by
  have h (t : ℝ) (ht : t ∈ Ioo 2 6) : HasDerivAt election.income.probBelow (1 / 4) t := by
    change HasDerivAt (uniformInterval 2 6 (by norm_num)).probBelow _ _
    rw [probBelow_eq_cdf]
    convert uniformInterval_hasDerivAt_cdf 2 6 (by norm_num) t ht using 1
    norm_num
  have hd := election.switching_deriv 1 (1 / 2) 0 (1 / 4) (1 / 4)
    (h _ (by norm_num [Election.targeted, election, mem_Ioo]))
    (h _ (by norm_num [Election.targeted, Election.threshold, election, posterior, mem_Ioo]))
  convert hd using 1
  norm_num [election, posterior]

/-- Reply costs have a uniform component and a fixed charge. The out-group income
law has mean two. Receptive voters raise their cutoff by one half. -/
def reply : Reply where
  outside := uniformInterval 0 4 (by norm_num)
  shift := 1 / 2
  noise := uniformInterval 0 1 (by norm_num)
  fixed := 1 / 48
  price := 1 / 6

private lemma checked : 1 - election.accepts (1 / 4) = 1 / 3 := by
  norm_num [Election.accepts, election, searchCutoff, posterior]
  rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
  norm_num

private lemma swings :
    reply.swing reply.outside election.mean = 1 / 8 ∧
    reply.swing election.income election.mean = 1 / 8 := by
  constructor <;> norm_num [Reply.swing, election, reply, probBelow] <;>
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
      uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])] <;> norm_num

/-- With a third of recipients checking, the two readings of the reply audience
give different numbers of votes. The first follows the text and the second the appendix. -/
theorem audiences :
    reply.recovered election (1 / 4) = 1 / 12 ∧
    reply.recovery election (election.accepts (1 / 4)) = 5 / 48 := by
  have ha : election.accepts (1 / 4) = 2 / 3 := by linarith [checked]
  rw [Reply.recovered, checked, ha]
  unfold Reply.recovery
  rw [swings.1, swings.2]
  norm_num [election]

/-- The reply cutoff is 23/48. The reply cost shock is uniform on the unit interval. -/
theorem trigger : reply.trigger election (1 / 4) = 23 / 48 := by
  rw [Reply.trigger, audiences.1]
  norm_num [reply]

/-- Anticipating a countercampaign cuts the equilibrium frequency from 1/2 to 1/4. -/
theorem with_reply_iff (f : ℝ) : reply.Equilibrium election f ↔ f = 1 / 4 := by
  have hgain : election.gain (1 / 4) = 1 / 18 := by
    have ha : election.accepts (1 / 4) = 2 / 3 := by linarith [checked]
    rw [Election.gain, ha]
    norm_num [election, probBelow, Election.threshold, posterior]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
      uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  have hreply : probBelow reply.noise (reply.trigger election (1 / 4)) = 23 / 48 := by
    rw [trigger, probBelow]
    norm_num [reply]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  have he : reply.Equilibrium election (1 / 4) := by
    refine ⟨by norm_num [mem_Icc], ?_⟩
    rw [Reply.netCutoff, Reply.penalty, hgain, hreply, audiences.1, probBelow]
    norm_num [election]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  have : MeasureTheory.NullSingletonClass (election.search : MeasureTheory.Measure ℝ) :=
    uniformInterval_noAtoms 0 1 (by norm_num)
  have : MeasureTheory.NullSingletonClass (election.income : MeasureTheory.Measure ℝ) :=
    uniformInterval_noAtoms 2 6 (by norm_num)
  have : MeasureTheory.NullSingletonClass (election.cost : MeasureTheory.Measure ℝ) :=
    uniformInterval_noAtoms 0 1 (by norm_num)
  have : MeasureTheory.NullSingletonClass (reply.noise : MeasureTheory.Measure ℝ) :=
    uniformInterval_noAtoms 0 1 (by norm_num)
  have hu := Reply.existsUnique_equilibrium (r := reply) regular
    (by norm_num [election]) (by norm_num [reply]) (by norm_num [reply])
  exact ⟨fun hf ↦ hu.unique hf he, fun h ↦ h.symm ▸ he⟩

/-- The same result directly from the voters' and both candidates' payoffs. The tax
gap is 1/2 and the cost of electing the sender after a persuasive reply is 1/4. -/
theorem supply_iff (f : ℝ) :
    f ∈ Icc (0 : ℝ) 1 ∧ reply.supply election 6 2 (1 / 2) (1 / 4) f = f ↔ f = 1 / 4 := by
  rw [← reply.equilibrium_iff_supply election regular (by norm_num [reply])
    (by norm_num [election]) (by norm_num) (by norm_num [reply]), with_reply_iff]

end MathEconLibExamples.Hatred.UniformElection
