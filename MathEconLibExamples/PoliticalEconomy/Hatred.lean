/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Voters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electoral returns to fabrication and equilibrium beliefs

Income and search costs are independently distributed within the in-group. After a
fabrication, only voters who do not investigate use the shifted income cutoff. The
electoral return determines the highest cost the candidate will pay. The fraction
of types below that cutoff must reproduce the probability used by voters.

The proof works with two sufficient statistics. The transfer base is (1 − p)Δy,
where p is the out-group population share. The in-group electorate share is 1 − ℓ,
which may differ from 1 − p. The reduced form takes voting
cutoffs as inputs. The population construction derives them from group income laws.
We work in the protection regime of `search_iff`.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Section III.A and appendix, Propositions 2–3, October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution MeasureTheory Set

namespace MathEconLibExamples.Hatred

/-- A voter compares income to the ordinary cutoff. A believer subtracts the
perceived harm from the change in out-group resources. Under a general income tax
alone, the two inputs are mean income and its difference from out-group income.
Targeted transfers shift both inputs without changing either group mean. -/
structure VotingCutoffs where
  /-- Income cutoff for an in-group voter who knows the group is harmless. -/
  ordinary : ℝ
  /-- Change in out-group resources per unit increase in the general tax. -/
  base : ℝ

/-- Reduced parameters for the election in the harmless state. A population and
policy determine these inputs. The signs in `Regular` apply to the poor-out-group
comparison, while the vote accounting also applies to a rich out-group. -/
structure Election extends VotingCutoffs where
  /-- Prior probability of harm. When q = 1 the harmless state is off path. -/
  q : ℝ
  /-- Price of self-protection. -/
  r : ℝ
  /-- Damage per unit of out-group resources after protection, δd. -/
  damage : ℝ
  /-- Share of votes held by the in-group. -/
  weight : ℝ
  /-- Marginal electoral opportunity cost of funds. -/
  price : ℝ
  /-- In-group income distribution. -/
  income : ValueDistribution
  /-- Private cost of verification. -/
  search : ValueDistribution
  /-- Candidate's private cost of fabrication. -/
  cost : ValueDistribution

namespace Election

variable (e : Election)

/-- Fraction of in-group voters accepting a false warning. -/
def accepts (f : ℝ) : ℝ := e.search.probAtLeast (searchCutoff e.q e.r f)

/-- At the opportunity cost of forgoing investigation, posted-price demand
counts exactly the voters who accept the story, including indifferent voters. -/
theorem accepts_eq_expectedAllocation (lo hi f : ℝ) :
    e.accepts f = e.search.expectedAllocation
      (SingleParameterProblem.postedPriceProblem lo hi (searchCutoff e.q e.r f)) :=
  (e.search.expectedAllocation_postedPriceProblem lo hi _).symm

/-- Income at which a believer is indifferent about redistribution. Ties go against it. -/
def threshold (f : ℝ) : ℝ := e.ordinary - posterior e.q f * e.damage * e.base

/-- Equation (2). The out-group's pro-redistribution vote share is unaffected by the story. -/
def support (outside believers f : ℝ) : ℝ :=
  (1 - e.weight) * outside + e.weight *
    ((1 - believers) * e.income.probBelow e.ordinary +
      believers * e.income.probBelow (e.threshold f))

/-- Share switching away from redistribution in response to a false warning. -/
def gain (f : ℝ) : ℝ :=
  e.weight * e.accepts f * (e.income.probBelow e.ordinary - e.income.probBelow (e.threshold f))

/-- Vote accounting cancels the out-group term, even with unequal voting power. -/
theorem gain_eq (outside f : ℝ) :
    e.support outside 0 f - e.support outside (e.accepts f) f = e.gain f := by
  unfold support gain
  ring

/-- For a larger fraction of believers to increase support, the strict CDF
must rise between the two voting thresholds. Flat subintervals and atoms are
allowed. This is the exact condition before imposing a sign on the transfer base. -/
theorem support_increases_iff_probBelow_lt {u v : ℝ} (huv : u < v)
    (hw : 0 < e.weight) (outside f : ℝ) :
    e.support outside u f < e.support outside v f ↔
      e.income.probBelow e.ordinary < e.income.probBelow (e.threshold f) := by
  rw [← sub_pos, show e.support outside v f - e.support outside u f =
    e.weight * (v - u) * (e.income.probBelow (e.threshold f) - e.income.probBelow e.ordinary) by
      unfold support
      ring, mul_pos_iff_of_pos_left (mul_pos hw (sub_pos.mpr huv)), sub_pos]

/-- Proposition 2. Strict gains require voters between the income cutoffs. Strict
monotonicity is imposed only on that interval, so bounded income support is allowed. -/
theorem support_increases_iff {u v f : ℝ} (huv : u < v) (hw : 0 < e.weight)
    (hd : 0 < posterior e.q f * e.damage)
    (hi : StrictMonoOn (e.income.probBelow) (uIcc e.ordinary (e.threshold f))) (outside : ℝ) :
    e.support outside u f < e.support outside v f ↔ e.base < 0 := by
  rw [e.support_increases_iff_probBelow_lt huv hw outside f,
    hi.lt_iff_lt left_mem_uIcc right_mem_uIcc, threshold, lt_sub_comm, sub_self]
  simp [mul_neg_iff, hd, not_lt.mpr hd.le]

/-- The candidate's maximum expenditure on a false message, at given voter beliefs. -/
def cutoff (f : ℝ) : ℝ := e.gain f / e.price

/-- Proposition 3. A positive net return is equivalent to cost below the cutoff. -/
theorem fabricate_iff (hp : 0 < e.price) (outside f k : ℝ) :
    1 - e.support outside 0 f <
      1 - e.support outside (e.accepts f) f - e.price * k ↔ k < e.cutoff f := by
  rw [cutoff, lt_div_iff₀ hp, ← e.gain_eq outside f]
  constructor <;> intro h <;> linarith

/-- At the cutoff routine campaigning and fabrication yield exactly the same vote share. -/
theorem indifferent (hp : 0 < e.price) (outside f : ℝ) :
    1 - e.support outside (e.accepts f) f - e.price * e.cutoff f =
      1 - e.support outside 0 f := by
  rw [cutoff, mul_div_cancel₀ _ hp.ne', ← e.gain_eq outside f]
  ring

/-- Fraction of candidates who fabricate given the probability anticipated by voters. -/
def response (f : ℝ) : ℝ := e.cost.probBelow (e.cutoff f)

/-- A consistent belief in the harmless state. Candidates choose routine campaigning at a tie. -/
def Equilibrium (f : ℝ) : Prop := f ∈ Icc (0 : ℝ) 1 ∧ e.response f = f

/-- The parameter signs for a poor out-group. -/
structure Regular : Prop where
  /-- A warning is possible even without fabrication. -/
  prior : e.q ∈ Ioc (0 : ℝ) 1
  /-- Nonnegative self-protection cost. -/
  protection : 0 ≤ e.r
  /-- Extra resources weakly raise damage. -/
  harm : 0 ≤ e.damage
  /-- The out-group weakly gains from redistribution. -/
  transfer : 0 ≤ e.base
  /-- Nonnegative voting weight. -/
  votes : 0 ≤ e.weight
  /-- Positive marginal cost of campaign funds. -/
  funds : 0 < e.price

/-- A larger verification threshold means fewer voters accept a fabricated warning. -/
theorem accepts_antitone {e : Election} (hq : e.q ∈ Ioc (0 : ℝ) 1) (hr : 0 ≤ e.r) :
    AntitoneOn e.accepts (Icc 0 1) := by
  intro f hf g hg hfg
  exact e.search.antitone_probAtLeast (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (posterior_antitone hq hf hg hfg) 1) hr)

/-- The income cutoff moves toward the ordinary voting threshold. -/
theorem threshold_mono (hq : e.q ∈ Ioc (0 : ℝ) 1) (hd : 0 ≤ e.damage) (hb : 0 ≤ e.base) :
    MonotoneOn e.threshold (Icc 0 1) := by
  intro f hf g hg hfg
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (posterior_antitone hq hf hg hfg) hd) hb) _

/-- Under a nonnegative transfer, the believer cutoff is weakly lower. -/
theorem threshold_le (hq : e.q ∈ Ioc (0 : ℝ) 1) (hd : 0 ≤ e.damage) (hb : 0 ≤ e.base)
    {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    e.threshold f ≤ e.ordinary :=
  sub_le_self _ (mul_nonneg (mul_nonneg
    (div_nonneg hq.1.le (warning_pos hq hf.1).le) hd) hb)

/-- Two forces reduce the return to fabrication. More voters check and those
who do not check change their votes over a smaller income interval. -/
theorem gain_antitone (h : e.Regular) : AntitoneOn e.gain (Icc 0 1) := by
  intro f hf g hg hfg
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (accepts_antitone h.prior h.protection hf hg hfg) h.votes)
    (sub_le_sub_left (monotone_probBelow _
          (e.threshold_mono h.prior h.harm h.transfer hf hg hfg)) _)
    (sub_nonneg.mpr (monotone_probBelow _ (e.threshold_le h.prior h.harm h.transfer hg)))
    (mul_nonneg h.votes (e.search.probAtLeast_nonneg _))

theorem cutoff_antitone (h : e.Regular) : AntitoneOn e.cutoff (Icc 0 1) :=
  fun _ hf _ hg hfg ↦ div_le_div_of_nonneg_right (e.gain_antitone h hf hg hfg) h.funds.le

/-- An approximate conjecture can be checked without iterating the response.
The conclusion is conditional on a consistent belief g, even with atoms. -/
theorem abs_sub_le_residual (h : e.Regular) {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (hg : e.Equilibrium g) : |f - g| ≤ |e.response f - f| :=
  e.cost.abs_sub_le_residual (e.cutoff_antitone h) hf hg.1 hg.2

/-- At any consistent belief, a larger response evaluated there implies a weakly larger
equilibrium belief for the second election, despite the endogenous change in credibility. -/
theorem equilibrium_le {e' : Election} {f g : ℝ} (h : e'.Regular) (hf : e.Equilibrium f)
    (hg : e'.Equilibrium g) (hc : e.response f ≤ e'.response f) : f ≤ g := by
  exact e'.cost.le_fixedPoint_of_le_probBelow (e'.cutoff_antitone h) hf.1 hg.1
    (hf.2.symm.le.trans hc) hg.2

/-- Consistency pins down a unique probability whenever an equilibrium exists, even at atoms. -/
theorem unique {f g : ℝ} (h : e.Regular) (hf : e.Equilibrium f) (hg : e.Equilibrium g) :
    f = g := le_antisymm (e.equilibrium_le h hf hg le_rfl) (e.equilibrium_le h hg hf le_rfl)

/-- Atomless private information makes both the audience and the electoral return
continuous functions of expected fabrication. -/
theorem continuous_accepts_gain (hq : e.q ∈ Ioc (0 : ℝ) 1)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)] :
    ContinuousOn e.accepts (Icc 0 1) ∧ ContinuousOn e.gain (Icc 0 1) := by
  have hp : ContinuousOn (posterior e.q) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun _ hf ↦ (warning_pos hq hf.1).ne')
  have ha : ContinuousOn e.accepts (Icc (0 : ℝ) 1) :=
    e.search.continuous_probAtLeast.comp_continuousOn
      ((continuousOn_const.sub hp).mul continuousOn_const)
  have ht : ContinuousOn e.threshold (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub ((hp.mul continuousOn_const).mul continuousOn_const)
  exact ⟨ha, (continuousOn_const.mul ha).mul
    (continuousOn_const.sub ((continuous_probBelow _).comp_continuousOn ht))⟩

/-- Proposition 3 with endogenous beliefs. Atomless type laws give existence by continuity.
The cutoff moves against the conjectured frequency of fabrication, giving uniqueness. -/
theorem existsUnique_equilibrium (h : e.Regular)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)]
    [NullSingletonClass (e.cost : Measure ℝ)] : ∃! f, e.Equilibrium f := by
  exact e.cost.existsUnique_probBelow_fixedPoint
    ((e.continuous_accepts_gain h.prior).2.div_const e.price)
    (e.cutoff_antitone h)

end Election

end MathEconLibExamples.Hatred
