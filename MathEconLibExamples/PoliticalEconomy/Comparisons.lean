/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Hatred
import Mathlib.Tactic.Linarith

/-!
# Equilibrium comparative statics for the supply of false warnings

Fix the old equilibrium belief. If the candidate's cutoff rises at that belief, it
also rises in equilibrium. A larger increase in the frequency of false messages would
itself discourage fabrication. This gives finite comparisons without differentiation
or a positive density everywhere. Flat parts of a distribution can produce equality.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Proposition 3(a)–(d) in the author's October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution MeasureTheory Set

namespace MathEconLibExamples.Hatred.Election

variable {e d : Election} {f g : ℝ}

/-- The old equilibrium suffices to determine the direction of the comparison.
The ordinary voting cutoff may move. The two environments share a cost law,
and only the new cutoff must be antitone. -/
theorem cutoff_le_iff (hd : d.Regular) (hf : e.Equilibrium f) (hg : d.Equilibrium g)
    (hc : e.cost = d.cost) : e.cutoff f ≤ d.cutoff g ↔ e.cutoff f ≤ d.cutoff f := by
  apply (d.cutoff_antitone hd).le_iff_le_at_fixedPoint d.cost.monotone_probBelow hf.1 hg.1 _ hg.2
  rw [← hc]
  exact hf.2

/-- Strict improvement at the old belief implies strict improvement at equilibrium. -/
theorem cutoff_lt_of_lt (hd : d.Regular) (hf : e.Equilibrium f) (hg : d.Equilibrium g)
    (hc : e.cost = d.cost) (h : e.cutoff f < d.cutoff f) : e.cutoff f < d.cutoff g := by
  apply (d.cutoff_antitone hd).lt_of_lt_at_fixedPoint d.cost.monotone_probBelow hf.1 hg.1 _ hg.2 h
  rw [← hc]
  exact hf.2

/-- The weak comparison also gives the direction of the equilibrium frequency. -/
theorem cutoff_le_of_le (hd : d.Regular) (hf : e.Equilibrium f) (hg : d.Equilibrium g)
    (hc : e.cost = d.cost) (h : e.cutoff f ≤ d.cutoff f) :
    e.cutoff f ≤ d.cutoff g ∧ f ≤ g := by
  have hcut := (cutoff_le_iff hd hf hg hc).mpr h
  refine ⟨hcut, ?_⟩
  rw [← hf.2, ← hg.2, response, response, hc]
  exact d.cost.monotone_probBelow hcut

/-- Fixed-cutoff version of Proposition 3(a)–(c). Increasing the prior, damage, transfer base,
in-group voting weight or verification costs, or reducing the price of funds,
weakly raises both equilibrium outcomes. The transfer base (1 − p)Δy captures
the effects of the income gap and population size at a fixed baseline cutoff.
Varying p with both group income laws fixed usually changes the ordinary cutoff.
See `PopulationChange` for a reversal. The voting weight 1 − ℓ can move independently.
A shift in verification costs is
allowed whenever the new distribution places less mass below every threshold. -/
theorem compare_equilibria (he : e.Regular) (hd : d.Regular)
    (hf : e.Equilibrium f) (hg : d.Equilibrium g)
    (hc : e.cost = d.cost) (hi : e.income = d.income) (hm : e.ordinary = d.ordinary)
    (hq : e.q ≤ d.q) (hr : d.r ≤ e.r) (hb : e.base ≤ d.base)
    (hh : e.damage ≤ d.damage) (hw : e.weight ≤ d.weight) (hp : d.price ≤ e.price)
    (hs : StochasticLE (e.search : Measure ℝ) (d.search : Measure ℝ)) :
    e.cutoff f ≤ d.cutoff g ∧ f ≤ g := by
  have hu : posterior e.q f ≤ posterior d.q f := by
    rw [posterior, posterior, div_le_div_iff₀ (warning_pos he.prior hf.1.1)
      (warning_pos hd.prior hf.1.1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hf.1.1]
  have hpos : 0 ≤ posterior e.q f :=
    div_nonneg he.prior.1.le (warning_pos he.prior hf.1.1).le
  have hupp : posterior d.q f ≤ 1 :=
    (div_le_one (warning_pos hd.prior hf.1.1)).mpr
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hd.prior.2) hf.1.1))
  have ha : e.accepts f ≤ d.accepts f := by
    exact (probAtLeast_le_of_stochasticLE hs _).trans
      (d.search.antitone_probAtLeast (mul_le_mul (sub_le_sub_left hu 1) hr
        hd.protection (sub_nonneg.mpr (hu.trans hupp))))
  have ht : d.threshold f ≤ e.threshold f := by
    unfold threshold
    rw [hm]
    exact sub_le_sub_left (mul_le_mul (mul_le_mul hu hh he.harm (hpos.trans hu))
      hb he.transfer (mul_nonneg (hpos.trans hu) hd.harm)) _
  have he₀ : 0 ≤ e.income.probBelow e.ordinary - e.income.probBelow (e.threshold f) :=
    sub_nonneg.mpr (monotone_probBelow _ (sub_le_self _ (mul_nonneg (mul_nonneg hpos he.harm)
      he.transfer)))
  have ha₀ : 0 ≤ e.accepts f := e.search.probAtLeast_nonneg _
  have hgain : e.gain f ≤ d.gain f := by
    unfold gain
    refine mul_le_mul (mul_le_mul hw ha ha₀ hd.votes) ?_ he₀
      (mul_nonneg hd.votes (ha₀.trans ha))
    rw [hm, hi]
    exact sub_le_sub_left (monotone_probBelow _ ht) _
  exact cutoff_le_of_le hd hf hg hc (div_le_div₀
    ((mul_nonneg (mul_nonneg he.votes ha₀) he₀ : 0 ≤ e.gain f).trans hgain) hgain hd.funds hp)

/-- Proposition 3(d). A higher campaign cost distribution decreases the frequency of
fabrication even after the improvement in credibility is taken into account. -/
theorem frequency_le_of_cost (he : e.Regular) (hf : e.Equilibrium f)
    {cost : ValueDistribution} (hg : ({ e with cost := cost } : Election).Equilibrium g)
    (hc : StochasticLE (e.cost : Measure ℝ) (cost : Measure ℝ)) : g ≤ f :=
  equilibrium_le _ he hg hf (probBelow_le_of_stochasticLE hc _)

end MathEconLibExamples.Hatred.Election
