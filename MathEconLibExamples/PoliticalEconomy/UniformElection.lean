/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Hatred
public import MathEconLib.ValueDistribution.Uniform
import Mathlib.Tactic.NormNum

/-!
# An interior equilibrium with uniform costs

Let the two groups have equal population and voting weights and mean incomes four
and two. The in-group has uniform income on [2,6]. At a fabrication probability of
one half, half the recipients check. Among the rest, voters with income between 5/2
and 3 switch sides. This attracts 1/32 of all votes, enough to make exactly half the
candidate types fabricate. The example applies Glaeser (2005), Propositions 1–3.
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
  norm_num [Election.gain, Election.accepts, Election.threshold, election, below,
    searchCutoff, posterior]
  rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
    uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc]),
    uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
  norm_num

/-- The campaign cutoff is 1/2 and reproduces voters' conjecture. -/
theorem equilibrium_iff (f : ℝ) : election.Equilibrium f ↔ f = 1 / 2 := by
  have he : election.Equilibrium (1 / 2) := by
    refine ⟨by norm_num [mem_Icc], ?_⟩
    rw [Election.response, Election.cutoff, votes, below]
    norm_num [election]
    rw [uniformInterval_probAtLeast _ _ _ _ (by norm_num [mem_Icc])]
    norm_num
  exact ⟨fun hf ↦ election.unique regular hf he, fun h ↦ h.symm ▸ he⟩

end MathEconLibExamples.Hatred.UniformElection
