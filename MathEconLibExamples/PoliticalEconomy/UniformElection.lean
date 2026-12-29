/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Economy
public import MathEconLibExamples.PoliticalEconomy.ReplyComparisons
public import MathEconLibExamples.PoliticalEconomy.Targeting
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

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

open MathEconLib MathEconLib.ValueDistribution Set MeasureTheory

namespace MathEconLibExamples.Hatred.UniformElection

/-- Uniform search and campaign costs, both on the unit interval. -/
def election : Election where
  q := 1 / 3
  r := 1
  damage := 1
  ordinary := 3
  base := 1
  weight := 1 / 2
  price := 1 / 16
  income := uniformInterval 2 6 (by norm_num)
  search := uniformInterval 0 1 (by norm_num)
  cost := uniformInterval 0 1 (by norm_num)

/-- Use two equally sized groups with mean endowments four and two. Varying
the support of the second law while keeping its midpoint at two will allow
a separate poll-tax example without changing the baseline cutoffs. -/
def population (a b : ℝ) (hab : a < b) : Economy where
  inside := uniformInterval 2 6 (by norm_num)
  outside := uniformInterval a b hab
  inside_integrable := uniformInterval_integrable_id _
  outside_integrable := uniformInterval_integrable_id _
  p := 1 / 2
  votes := 1 / 2
  population := by norm_num [mem_Ioo]
  electorate := by norm_num [mem_Icc]
  q := 1 / 3
  prior := by norm_num [mem_Ioo]
  d := 3
  δ := 1 / 3
  r := 1
  damage := by norm_num
  fraction := by norm_num [mem_Icc]
  protection := by norm_num
  price := 1 / 16
  funds := by norm_num
  search := uniformInterval 0 1 (by norm_num)
  cost := uniformInterval 0 1 (by norm_num)

/-- The original reply calculation uses the entire out-group distribution on [0,4]. -/
def baseline : Economy := population 0 4 (by norm_num)

/-- Integrating the two income laws recovers the numerical election used below. -/
theorem baseline_eq : baseline.election = election := by
  norm_num [baseline, population, Economy.election, Economy.mean, Economy.insideMean,
    Economy.outsideMean, uniformInterval_integral_id, election]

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

private lemma income_deriv (t : ℝ) (ht : t ∈ Ioo 2 6) :
    HasDerivAt election.income.probBelow (1 / 4) t := by
  change HasDerivAt (uniformInterval 2 6 (by norm_num)).probBelow _ _
  rw [probBelow_eq_cdf]
  convert uniformInterval_hasDerivAt_cdf 2 6 (by norm_num) t ht using 1
  norm_num

/-- The change in the strict CDF between the two thresholds directly determines
the sign of the vote change when the fraction of believers rises. -/
theorem support_falls (outside : ℝ) :
    election.support outside (election.accepts (1 / 2)) (1 / 2) <
      election.support outside 0 (1 / 2) := by
  rw [← sub_pos, election.gain_eq, votes]
  norm_num

private lemma baseline_protects {t : ℝ} (ht : 0 ≤ t) : baseline.Protects t := by
  rw [Economy.Protects, baseline_eq]
  norm_num [baseline, population, Economy.resources, Economy.mean, Economy.insideMean,
    Economy.outsideMean, uniformInterval_integral_id, election]
  linarith

/-- The baseline frequency is also the unique solution in primitive payoffs
for either tax platform, with the second rate half a unit above the first. -/
theorem baseline_consistent_iff (f : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    baseline.Consistent t (1 / 2) f ↔ f = 1 / 2 := by
  rw [baseline.consistent_iff (baseline_protects ht) (by norm_num), baseline_eq, equilibrium_iff]

/-- At the baseline belief, raising the targeted tax ratio reduces the fraction
of in-group incomes between the two voting cutoffs. Both cutoffs are interior.
Use the price-theory derivative of the uniform CDF at each cutoff. -/
theorem targeting_derivative :
    HasDerivAt (fun t ↦ election.income.probBelow (election.targeted 1 t).ordinary -
      election.income.probBelow ((election.targeted 1 t).threshold (1 / 2))) (-(1 / 8)) 0 := by
  have hd := election.switching_deriv 1 (1 / 2) 0 (1 / 4) (1 / 4)
    (income_deriv _ (by norm_num [Election.targeted, election, mem_Ioo]))
    (income_deriv _ (by
      norm_num [Election.targeted, Election.threshold, election, posterior, mem_Ioo]))
  convert hd using 1
  norm_num [election, posterior]

/-- With the actual interior densities, the stronger paper inequality fails at baseline. -/
theorem original_condition_fails :
    ¬ (1 / 4 : ℝ) * 1 < (1 / 4) * (posterior election.q (1 / 2) * election.damage) := by
  norm_num [election, posterior]

/-- Moving from 0 to -1 / 8 strictly raises the equilibrium expenditure cutoff
in the existing example. Existence and uniqueness are proved for the new policy. -/
theorem policy_instance :
    ∃! g, (election.targeted 1 (-(1 / 8))).Equilibrium g ∧
      election.cutoff (1 / 2) < (election.targeted 1 (-(1 / 8))).cutoff g := by
  let d := election.targeted 1 (-(1 / 8))
  have hx : d.Regular := by
    constructor <;> norm_num [d, Election.targeted, election, mem_Ioc]
  have : NullSingletonClass (d.search : Measure ℝ) := uniformInterval_noAtoms 0 1 (by norm_num)
  have : NullSingletonClass (d.income : Measure ℝ) := uniformInterval_noAtoms 2 6 (by norm_num)
  have : NullSingletonClass (d.cost : Measure ℝ) := uniformInterval_noAtoms 0 1 (by norm_num)
  obtain ⟨g, hg, hu⟩ := d.existsUnique_equilibrium hx
  refine ⟨g, ⟨hg, ?_⟩, fun t ht ↦ hu t ht.1⟩
  have h0 : election.targeted 1 0 = election := by simp [Election.targeted]
  have hf : (election.targeted 1 0).Equilibrium (1 / 2) := by
    rw [h0]
    exact (equilibrium_iff _).2 rfl
  have hw : 0 < election.weight * election.accepts (1 / 2) := by
    norm_num [election, Election.accepts, searchCutoff, posterior]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  have better := election.targeted_cutoff_lt_of_deriv (ρ := 1) (x := -(1 / 8)) (y := 0)
    (by norm_num) hx hf hg hw
  rw [h0] at better
  apply better
  intro t ht
  refine ⟨1 / 4, 1 / 4, income_deriv _ ?_, income_deriv _ ?_, ?_⟩
  · norm_num [election, Election.targeted, mem_Ioo]
    constructor <;> linarith [ht.1, ht.2]
  · norm_num [election, Election.targeted, Election.threshold, posterior, mem_Ioo]
    constructor <;> linarith [ht.1, ht.2]
  · norm_num [election, posterior]

/-- For the poll-tax experiment the out-group law is uniform on [1,3].
The same baseline election obtains and everyone can pay the proposed tax.
The difference in general tax rates is 1/2. An extra tax of 1/16 on the
anti-redistribution platform moves the policy ratio from 0 to −1/8. -/
def taxable : Economy := population 1 3 (by norm_num)

/-- Check the tax ratio, ability to pay and protection incentives directly. -/
theorem policy_inputs :
    taxable.election = election ∧
    (∀ᵐ y ∂(taxable.outside : Measure ℝ), (1 : ℝ) / 16 < y) ∧
    (∀ a ∈ Icc (0 : ℝ) (1 / 16), election.r <
      election.q * (3 * (2 - a) - election.damage * (2 - a))) ∧
    ((0 : ℝ) - 1 / 16) / (1 / 2 - 0) = -(1 / 8) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · norm_num [taxable, population, Economy.election, Economy.mean, Economy.insideMean,
      Economy.outsideMean, uniformInterval_integral_id, election]
  · have hs : ∀ᵐ y ∂(taxable.outside : Measure ℝ), y ∈ Icc (1 : ℝ) 3 :=
      uniformInterval_supported 1 3 (by norm_num)
    exact hs.mono fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1
  · intro a ha
    norm_num [election]
    linarith [ha.2]

/-- With the same demographic mean and positive tax gap, implementation of the
poll tax gives a strictly higher equilibrium spending cutoff. -/
theorem policy_from_population :
    ∃! g, (taxable.election.targeted (taxable.p / (1 - taxable.p))
      ((0 - 1 / 16) / (1 / 2 - 0))).Equilibrium g ∧
      taxable.election.cutoff (1 / 2) <
      (taxable.election.targeted (taxable.p / (1 - taxable.p))
        ((0 - 1 / 16) / (1 / 2 - 0))).cutoff g := by
  rw [policy_inputs.1, policy_inputs.2.2.2,
    show taxable.p / (1 - taxable.p) = 1 by norm_num [taxable, population]]
  exact policy_instance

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
    reply.swing reply.outside election.ordinary = 1 / 8 ∧
    reply.swing election.income election.ordinary = 1 / 8 := by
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

/-- Indexing damage by after-tax resources leaves the reply calculation unchanged
as long as protection remains profitable. The reply and the electorate use the
same out-group law. -/
theorem reply_from_population (f : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    reply.outside = baseline.outside ∧
    ((f ∈ Icc (0 : ℝ) 1 ∧ reply.supply baseline.election (baseline.d * baseline.resources t)
      (baseline.election.damage * baseline.resources t) (1 / 2) (1 / 4) f = f) ↔ f = 1 / 4) := by
  refine ⟨rfl, ?_⟩
  rw [baseline_eq]
  have hprior := baseline_protects ht
  rw [Economy.Protects, baseline_eq] at hprior
  rw [← reply.equilibrium_iff_supply election regular (by norm_num [reply]) hprior.le
    (by norm_num) (by norm_num [reply]), with_reply_iff]

end MathEconLibExamples.Hatred.UniformElection
