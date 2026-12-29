/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Countercampaign

/-!
# Comparative statics with an endogenous countercampaign

Compare two equilibria directly. A more expensive reply makes fabrication more
attractive. In turn, more frequent fabrication makes checking more attractive,
expanding the audience for a reply. The first comparison shows why that feedback
cannot reverse the direct effects on the two cutoffs. The second allows a general
downward shift in verification costs.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Proposition 5, with the audience specified in Section III.C of the October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution MeasureTheory Set

namespace MathEconLibExamples.Hatred.Reply

variable {r : Reply} {e : Election} {f g : ℝ}

/-- The mere possibility of a response weakly deters fabrication. -/
theorem deterrence (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift)
    (hf : r.Equilibrium e f) (hg : e.Equilibrium g) : f ≤ g := by
  have he : r.netCutoff e f ≤ e.cutoff f := div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg (probBelow_mem _ _).1 (recovered_nonneg h hw hs f))) h.funds.le
  exact e.cost.le_fixedPoint_of_le_probBelow (e.cutoff_antitone h) hf.1 hg.1
    (hf.2.symm.le.trans (e.cost.monotone_probBelow he)) hg.2

/-- Change the fixed cost A and the responding candidate's opportunity cost of funds. -/
def reprice (r : Reply) (A c : ℝ) : Reply := { r with fixed := A, price := c }

/-- Proposition 5. Increasing either cost of replying lowers the reply cutoff and
raises the sender's cutoff. At flat portions of a type distribution equality is possible. -/
theorem higher_costs {A c : ℝ} (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift)
    (hp : 0 < r.price) (hA : r.fixed ≤ A) (hc : r.price ≤ c)
    (hf : r.Equilibrium e f) (hg : (r.reprice A c).Equilibrium e g) :
    (r.reprice A c).trigger e g ≤ r.trigger e f ∧
      r.netCutoff e f ≤ (r.reprice A c).netCutoff e g ∧ f ≤ g := by
  let d := r.reprice A c
  have h₀ := recovered_nonneg h hw hs f
  have htr : d.trigger e f ≤ r.trigger e f :=
    sub_le_sub (div_le_div_of_nonneg_left h₀ hp hc) hA
  have hnet : r.netCutoff e f ≤ d.netCutoff e f :=
    div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (r.noise.monotone_probBelow htr) h₀) _) h.funds.le
  have hcut : r.netCutoff e f ≤ d.netCutoff e g :=
    ((netCutoff_antitone (r := d) h hw hs (hp.trans_le hc)).le_iff_le_at_fixedPoint
      e.cost.monotone_probBelow hf.1 hg.1 hf.2 hg.2).mpr hnet
  have hfg := hf.2.symm.le.trans ((e.cost.monotone_probBelow hcut).trans hg.2.le)
  refine ⟨?_, hcut, hfg⟩
  rcases hfg.eq_or_lt with he | hl
  · exact he ▸ htr
  by_contra! hrev
  have hpen : r.penalty e f ≤ d.penalty e g :=
    mul_le_mul (r.noise.monotone_probBelow hrev.le) (recovered_mono h hs hf.1 hg.1 hfg)
      h₀ (probBelow_mem _ _).1
  have hback : d.netCutoff e g ≤ r.netCutoff e f :=
    div_le_div_of_nonneg_right (sub_le_sub (e.gain_antitone h hf.1 hg.1 hfg) hpen) h.funds.le
  exact hl.not_ge (hg.2.symm.le.trans ((e.cost.monotone_probBelow hback).trans hf.2.le))

/-- Lower verification costs enlarge the equilibrium audience and raise the reply cutoff.
Verification costs are ordered by first-order stochastic dominance. -/
theorem easier_search {D : ValueDistribution} (h : e.Regular) (hw : e.weight ≤ 1)
    (hs : 0 ≤ r.shift) (hp : 0 < r.price)
    (hd : StochasticLE (D : Measure ℝ) (e.search : Measure ℝ))
    (hf : r.Equilibrium e f) (hg : r.Equilibrium { e with search := D } g) :
    ({ e with search := D } : Election).accepts g ≤ e.accepts f ∧
      r.trigger e f ≤ r.trigger { e with search := D } g := by
  let d := { e with search := D }
  have hr : d.Regular :=
    ⟨h.prior, h.protection, h.harm, h.transfer, h.votes, h.funds⟩
  have ha : d.accepts g ≤ e.accepts f := by
    by_contra! hrev
    have hgf : g < f := by
      by_contra! hfg
      exact hrev.not_ge ((Election.accepts_antitone hr.prior hr.protection hf.1 hg.1 hfg).trans
        (probAtLeast_le_of_stochasticLE hd _))
    have hgains : e.gain f ≤ d.gain g :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrev.le h.votes)
        (sub_le_sub_left (monotone_probBelow _
          (e.threshold_mono h.prior h.harm h.transfer hg.1 hf.1 hgf.le)) _)
        (sub_nonneg.mpr (monotone_probBelow _ (e.threshold_le h.prior h.harm h.transfer hf.1)))
        (mul_nonneg h.votes (D.probAtLeast_nonneg _))
    have hrec : r.recovered d g ≤ r.recovered e f :=
      recovery_mono h hs (sub_le_sub_left hrev.le _)
    have hpen : r.penalty d g ≤ r.penalty e f :=
      mul_le_mul (r.noise.monotone_probBelow (sub_le_sub_right
        (div_le_div_of_nonneg_right hrec hp.le) r.fixed)) hrec
        (recovered_nonneg hr hw hs _) (probBelow_mem _ _).1
    have hnet : r.netCutoff e f ≤ r.netCutoff d g :=
      div_le_div_of_nonneg_right (sub_le_sub hgains hpen) h.funds.le
    exact hgf.not_ge (hf.2.symm.le.trans ((e.cost.monotone_probBelow hnet).trans hg.2.le))
  exact ⟨ha, sub_le_sub_right (div_le_div_of_nonneg_right
    (recovery_mono h hs (sub_le_sub_left ha _)) hp.le) _⟩

end MathEconLibExamples.Hatred.Reply
