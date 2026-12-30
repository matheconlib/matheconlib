/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Aggregation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Population, policy and the reduced election

Population shares determine the economy-wide mean. Voting weights determine the
political value of a given change in ballots. Keeping them distinct permits the
experiment in Proposition 3(b). A reference tax rate determines out-group
resources for the protection decision. The voting calculation compares two
platforms using the same protected damage per unit of resources.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Sections II and III.A, especially pp. 58–61.
-/

@[expose] public section
noncomputable section

open MathEconLib MeasureTheory Set

namespace MathEconLibExamples.Hatred

/-- Primitives for two groups with positive population shares. Either group may
have no votes. Both states have positive prior probability. The income ordering
and the incentive to protect after a warning are separate hypotheses. -/
structure Economy where
  /-- Income laws before redistribution. -/
  inside : ValueDistribution
  outside : ValueDistribution
  inside_integrable : Integrable (fun y ↦ y) (inside : Measure ℝ)
  outside_integrable : Integrable (fun y ↦ y) (outside : Measure ℝ)
  /-- Out-group population and voting shares. -/
  p : ℝ
  votes : ℝ
  population : p ∈ Ioo (0 : ℝ) 1
  electorate : votes ∈ Icc (0 : ℝ) 1
  /-- Prior probability of the harmful state. -/
  q : ℝ
  prior : q ∈ Ioo (0 : ℝ) 1
  /-- Cost of protection, initial damage per unit and residual fraction. -/
  r : ℝ
  d : ℝ
  δ : ℝ
  protection : 0 ≤ r
  damage : 0 < d
  fraction : δ ∈ Icc (0 : ℝ) 1
  /-- Opportunity cost of campaign funds. -/
  price : ℝ
  funds : 0 < price
  /-- Verification costs are drawn independently of in-group income. -/
  search : ValueDistribution
  /-- Sender costs determine the fraction fabricating at a given cutoff. -/
  cost : ValueDistribution

namespace Economy

variable (E : Economy)

/-- Average in-group endowment. -/
def insideMean : ℝ := ∫ y, y ∂(E.inside : Measure ℝ)

/-- Average out-group endowment. -/
def outsideMean : ℝ := ∫ y, y ∂(E.outside : Measure ℝ)

/-- Tax revenue per unit of the general tax, including both populations. -/
def mean : ℝ := (1 - E.p) * E.insideMean + E.p * E.outsideMean

/-- Out-group income after a proportional tax and an equal per capita rebate. -/
def resources (t : ℝ) : ℝ := E.outsideMean + t * (E.mean - E.outsideMean)

/-- The baseline reduced form. Its ordinary threshold equals mean income. -/
def election : Election where
  q := E.q
  r := E.r
  damage := E.δ * E.d
  ordinary := E.mean
  base := E.mean - E.outsideMean
  weight := 1 - E.votes
  price := E.price
  income := E.inside
  search := E.search
  cost := E.cost

/-- The tax base depends on the population share, independently of voting rights. -/
theorem base_eq : E.election.base = (1 - E.p) * (E.insideMean - E.outsideMean) :=
  transfer_base E.p E.insideMean E.outsideMean

theorem weight_mem : E.election.weight ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr E.electorate.2, sub_le_self _ E.electorate.1⟩

/-- The poor-out-group signs follow from one ordering of mean incomes. -/
theorem regular (h : E.outsideMean ≤ E.insideMean) : E.election.Regular := by
  refine ⟨⟨E.prior.1, E.prior.2.le⟩, E.protection, mul_nonneg E.fraction.1 E.damage.le,
    ?_, E.weight_mem.1, E.funds⟩
  rw [E.base_eq]
  exact mul_nonneg (sub_nonneg.mpr E.population.2.le) (sub_nonneg.mpr h)

/-- Protection saves the fraction 1 − δ of damage on the same after-tax resources.
Strict profitability at the prior suffices at every posterior after a warning. -/
def Protects (t : ℝ) : Prop :=
  E.r < E.q * (E.d * E.resources t - E.election.damage * E.resources t)

/-- Consistency written in terms of the private decisions under a positive tax gap.
The out-group share voting for redistribution is also derived from its income law. -/
def Consistent (t taxGap f : ℝ) : Prop :=
  f ∈ Icc (0 : ℝ) 1 ∧ E.election.supply (E.outside.probBelow E.mean)
    (E.d * E.resources t) (E.election.damage * E.resources t) taxGap f = f

/-- With protection profitable at the prior, the reduced response counts exactly
the types preferring fabrication under the primitive prices and income laws. -/
theorem consistent_iff {t taxGap f : ℝ} (hp : E.Protects t) (hg : 0 < taxGap) :
    E.Consistent t taxGap f ↔ E.election.Equilibrium f := by
  refine and_congr_right fun hf ↦ ?_
  obtain ⟨hu, ht⟩ := E.election.protection_of_prior (loss := E.d * E.resources t)
    (residual := E.election.damage * E.resources t) ⟨E.prior.1, E.prior.2.le⟩ E.protection hp.le hf
  rw [E.election.response_eq_supply (E.outside.probBelow E.mean) E.funds E.protection hu ht hg]

/-- Change the out-group share under equal voting rights, keeping both income
laws fixed. Extend the formula to real x to take derivatives at interior shares. -/
def perCapita (x : ℝ) : Election :=
  let m := (1 - x) * E.insideMean + x * E.outsideMean
  { E.election with ordinary := m, base := m - E.outsideMean, weight := 1 - x }

theorem perCapita_eq (h : E.votes = E.p) : E.perCapita E.p = E.election := by
  simp [perCapita, election, mean, h]

/-- Direct population effect in Proposition 3(a) at a fixed conjecture.
The first term in brackets accounts for the motion of both income cutoffs.
The second is the loss from the smaller in-group voting weight. -/
theorem perCapita_cutoff_deriv (x f upper lower : ℝ)
    (hu : HasDerivAt E.inside.probBelow upper (E.perCapita x).ordinary)
    (hl : HasDerivAt E.inside.probBelow lower ((E.perCapita x).threshold f)) :
    HasDerivAt (fun t ↦ (E.perCapita t).cutoff f)
      (E.election.accepts f * ((1 - x) * (E.insideMean - E.outsideMean) *
        ((1 - posterior E.q f * E.election.damage) * lower - upper) -
        (E.inside.probBelow (E.perCapita x).ordinary -
          E.inside.probBelow ((E.perCapita x).threshold f))) / E.price) x := by
  have hw : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
  have hm := (hw.mul_const E.insideMean).add ((hasDerivAt_id' x).mul_const E.outsideMean)
  have hb := hm.sub ((hm.sub_const E.outsideMean).const_mul
    (posterior E.q f * E.election.damage))
  have hs := (hu.comp x hm).sub (hl.comp x hb)
  convert (((hw.mul_const (E.election.accepts f)).mul hs).div_const E.price) using 1
  · rfl
  · simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, perCapita,
      Election.threshold, election]
    ring

end Economy

end MathEconLibExamples.Hatred
