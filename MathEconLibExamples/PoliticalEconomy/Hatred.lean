/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Voters
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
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
which may differ from 1 − p. Mean income and the income laws are taken as inputs.
We work in the protection regime of `search_iff`.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Section III.A and appendix, Propositions 2–3, October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MeasureTheory Set

namespace MathEconLibExamples.Hatred

/-- The probability of falling strictly below the cutoff is continuous for atomless types. -/
theorem continuous_below (D : ValueDistribution) [NullSingletonClass (D : Measure ℝ)] :
    Continuous (below D) := by
  have he : below D = fun t ↦ ∫ _ in Iio t, (1 : ℝ) ∂(D : Measure ℝ) := by
    funext t
    rw [below, D.probAtLeast_eq_one_sub_measure_Iio]
    simp
  rw [he, continuous_iff_continuousAt]
  intro t
  have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Iio (t + 1)) (D : Measure ℝ) :=
    (integrable_const _).integrableOn
  exact h.continuousOn_Iic_primitive_Iio.continuousAt (Iic_mem_nhds (by linarith))

/-- Reduced parameters for the election in the harmless state. -/
structure Election where
  /-- Prior probability of harm. -/
  q : ℝ
  /-- Price of self-protection. -/
  r : ℝ
  /-- Damage per unit of out-group resources after protection, δd. -/
  damage : ℝ
  /-- Population mean income, the voting cutoff without a warning. -/
  mean : ℝ
  /-- Mean income minus mean out-group income. -/
  base : ℝ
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

/-- One fixed-point argument covers the baseline and the countercampaign. -/
theorem existsUnique_frequency {K : ℝ → ℝ} (D : ValueDistribution)
    [NullSingletonClass (D : Measure ℝ)]
    (hc : ContinuousOn K (Icc 0 1)) (ha : AntitoneOn K (Icc 0 1)) :
    ∃! f, f ∈ Icc (0 : ℝ) 1 ∧ below D (K f) = f := by
  obtain ⟨f, hf, he⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    ((continuous_below D).comp_continuousOn hc) zero_le_one (fun _ _ ↦ below_mem _ _)
  have hle {a b : ℝ} (ha' : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (ea : below D (K a) = a) (eb : below D (K b) = b) : a ≤ b := by
    by_contra! hba
    exact hba.not_ge (ea.symm.le.trans ((below_mono D (ha hb ha' hba.le)).trans eb.le))
  exact ⟨f, ⟨hf, he⟩, fun _ hg ↦
    le_antisymm (hle hg.1 hf hg.2 he) (hle hf hg.1 he hg.2)⟩

namespace Election

variable (e : Election)

/-- Fraction of in-group voters accepting a false warning. -/
def accepts (f : ℝ) : ℝ := 1 - below e.search (searchCutoff e.q e.r f)

/-- Highest income at which a believer weakly favors redistribution. -/
def threshold (f : ℝ) : ℝ := e.mean - posterior e.q f * e.damage * e.base

/-- Equation (2). The out-group's pro-redistribution vote share is unaffected by the story. -/
def support (outside believers f : ℝ) : ℝ :=
  (1 - e.weight) * outside + e.weight *
    ((1 - believers) * below e.income e.mean + believers * below e.income (e.threshold f))

/-- Share switching away from redistribution in response to a false warning. -/
def gain (f : ℝ) : ℝ :=
  e.weight * e.accepts f * (below e.income e.mean - below e.income (e.threshold f))

/-- Vote accounting cancels the out-group term, even with unequal voting power. -/
theorem gain_eq (outside f : ℝ) :
    e.support outside 0 f - e.support outside (e.accepts f) f = e.gain f := by
  unfold support gain
  ring

/-- Proposition 2. Strict gains require voters between the income cutoffs. Strict
monotonicity is imposed only on that interval, so bounded income support is allowed. -/
theorem support_increases_iff {u v f : ℝ} (huv : u < v) (hw : 0 < e.weight)
    (hd : 0 < posterior e.q f * e.damage)
    (hi : StrictMonoOn (below e.income) (uIcc e.mean (e.threshold f))) (outside : ℝ) :
    e.support outside u f < e.support outside v f ↔ e.base < 0 := by
  rw [← sub_pos, show e.support outside v f - e.support outside u f =
    e.weight * (v - u) * (below e.income (e.threshold f) - below e.income e.mean) by
      unfold support
      ring, mul_pos_iff_of_pos_left (mul_pos hw (sub_pos.mpr huv)), sub_pos,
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
def response (f : ℝ) : ℝ := below e.cost (e.cutoff f)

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
theorem accepts_antitone {e : Election} (h : e.Regular) : AntitoneOn e.accepts (Icc 0 1) := by
  intro f hf g hg hfg
  exact sub_le_sub_left (below_mono _ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (posterior_antitone h.prior hf hg hfg) 1) h.protection)) _

/-- The income cutoff moves toward the ordinary voting threshold. -/
theorem threshold_mono (h : e.Regular) : MonotoneOn e.threshold (Icc 0 1) := by
  intro f hf g hg hfg
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (posterior_antitone h.prior hf hg hfg) h.harm) h.transfer) _

theorem threshold_le (h : e.Regular) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) :
    e.threshold f ≤ e.mean :=
  sub_le_self _ (mul_nonneg (mul_nonneg
    (div_nonneg h.prior.1.le (warning_pos h.prior hf.1).le) h.harm) h.transfer)

/-- Two forces reduce the return to fabrication. More voters check and those
who do not check change their votes over a smaller income interval. -/
theorem gain_antitone (h : e.Regular) : AntitoneOn e.gain (Icc 0 1) := by
  intro f hf g hg hfg
  exact mul_le_mul (mul_le_mul_of_nonneg_left (accepts_antitone h hf hg hfg) h.votes)
    (sub_le_sub_left (below_mono _ (e.threshold_mono h hf hg hfg)) _)
    (sub_nonneg.mpr (below_mono _ (e.threshold_le h hg)))
    (mul_nonneg h.votes (sub_nonneg.mpr (below_mem _ _).2))

theorem cutoff_antitone (h : e.Regular) : AntitoneOn e.cutoff (Icc 0 1) :=
  fun _ hf _ hg hfg ↦ div_le_div_of_nonneg_right (e.gain_antitone h hf hg hfg) h.funds.le

/-- At any consistent belief, a larger response evaluated there implies a weakly larger
equilibrium belief for the second election, despite the endogenous change in credibility. -/
theorem equilibrium_le {e' : Election} {f g : ℝ} (h : e'.Regular) (hf : e.Equilibrium f)
    (hg : e'.Equilibrium g) (hc : e.response f ≤ e'.response f) : f ≤ g := by
  by_contra! hgf
  exact (not_le.mpr hgf) (hf.2.symm.le.trans (hc.trans
    (((below_mono _) (e'.cutoff_antitone h hg.1 hf.1 hgf.le)).trans hg.2.le)))

/-- Consistency pins down a unique probability whenever an equilibrium exists, even at atoms. -/
theorem unique {f g : ℝ} (h : e.Regular) (hf : e.Equilibrium f) (hg : e.Equilibrium g) :
    f = g := le_antisymm (e.equilibrium_le h hf hg le_rfl) (e.equilibrium_le h hg hf le_rfl)

/-- Atomless private information makes both the audience and the electoral return
continuous functions of expected fabrication. -/
theorem continuous_accepts_gain (h : e.Regular)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)] :
    ContinuousOn e.accepts (Icc 0 1) ∧ ContinuousOn e.gain (Icc 0 1) := by
  have hp : ContinuousOn (posterior e.q) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun _ hf ↦ (warning_pos h.prior hf.1).ne')
  have ha : ContinuousOn e.accepts (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub ((continuous_below _).comp_continuousOn
      ((continuousOn_const.sub hp).mul continuousOn_const))
  have ht : ContinuousOn e.threshold (Icc (0 : ℝ) 1) :=
    continuousOn_const.sub ((hp.mul continuousOn_const).mul continuousOn_const)
  exact ⟨ha, (continuousOn_const.mul ha).mul
    (continuousOn_const.sub ((continuous_below _).comp_continuousOn ht))⟩

/-- Proposition 3 with endogenous beliefs. Atomless type laws give existence by continuity.
The cutoff moves against the conjectured frequency of fabrication, giving uniqueness. -/
theorem existsUnique_equilibrium (h : e.Regular)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)]
    [NullSingletonClass (e.cost : Measure ℝ)] : ∃! f, e.Equilibrium f := by
  exact existsUnique_frequency e.cost ((e.continuous_accepts_gain h).2.div_const e.price)
    (e.cutoff_antitone h)

end Election

end MathEconLibExamples.Hatred
