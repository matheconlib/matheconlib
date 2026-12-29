/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Comparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A countercampaign against the sender

After a fabrication the other candidate may pay to draw attention to the sender's
conduct. The reply persuades out-group voters and in-group voters who checked the
story. Its expected electoral cost to the sender is the probability of a reply times
the share of votes recovered. Both terms rise weakly with the expected frequency of
fabrication. The resulting one-dimensional response is again antitone.

## Source convention

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
We use the behavior specified in Section III.C, pp. 23–24 of the author's October 26,
2004 draft. In-group voters who investigate can be persuaded, so their share is H.
The displayed reply cutoff in the proof of Proposition 5 on p. 43 uses 1 − H instead.
The identity `audience_difference` quantifies the effect of the two conventions.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution Set MeasureTheory

namespace MathEconLibExamples.Hatred

/-- Parameters of the pro-redistribution candidate's response to a false warning. -/
structure Reply where
  /-- Out-group income distribution. -/
  outside : ValueDistribution
  /-- Shift in the voting cutoff for a receptive voter, w / (t_R − t_A). -/
  shift : ℝ
  /-- Distribution of the idiosyncratic cost of replying. -/
  noise : ValueDistribution
  /-- Common component A of reply costs. -/
  fixed : ℝ
  /-- Opportunity cost of funds for the candidate who can reply. -/
  price : ℝ

namespace Reply

variable (r : Reply) (e : Election)

/-- A receptive voter now attaches a cost `w` to electing the sender. -/
theorem receptive_iff {taxGap : ℝ} (ht : 0 < taxGap) (mean income w : ℝ) :
    0 < taxGap * (mean - income) + w ↔ income < mean + w / taxGap := by
  conv_rhs => rw [← sub_lt_iff_lt_add', lt_div_iff₀ ht]
  constructor <;> intro h <;> linarith

/-- Receptive voters in a group with income law D who switch to the responding candidate. -/
def swing (D : ValueDistribution) (mean : ℝ) : ℝ :=
  probBelow D (mean + r.shift) - probBelow D mean

/-- Votes recovered if the fraction of receptive in-group voters is u. -/
def recovery (u : ℝ) : ℝ :=
  (1 - e.weight) * r.swing r.outside e.ordinary + e.weight * u * r.swing e.income e.ordinary

/-- The effect of substituting non-investigators for investigators. -/
theorem audience_difference (u : ℝ) :
    r.recovery e u - r.recovery e (1 - u) =
      e.weight * (2 * u - 1) * r.swing e.income e.ordinary := by
  unfold recovery
  ring

/-- Actual electorate persuaded by a reply in the harmless state. -/
def recovered (f : ℝ) : ℝ := r.recovery e (1 - e.accepts f)

/-- Proposition 5's threshold for the idiosyncratic component of reply costs. -/
def trigger (f : ℝ) : ℝ := r.recovered e f / r.price - r.fixed

/-- Strict preference for replying. -/
theorem reply_iff (hp : 0 < r.price) (f a : ℝ) :
    r.price * (r.fixed + a) < r.recovered e f ↔ a < r.trigger e f := by
  rw [trigger, lt_sub_iff_add_lt, lt_div_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- The responding candidate breaks even at the threshold. -/
theorem reply_indifferent (hp : 0 < r.price) (f : ℝ) :
    r.price * (r.fixed + r.trigger e f) = r.recovered e f := by
  rw [trigger, add_sub_cancel, mul_div_cancel₀ _ hp.ne']

/-- Expected loss from inducing a reply. -/
def penalty (f : ℝ) : ℝ := r.noise.probBelow (r.trigger e f) * r.recovered e f

/-- Sender's cutoff after accounting for the risk of a reply. -/
def netCutoff (f : ℝ) : ℝ := (e.gain f - r.penalty e f) / e.price

/-- The sender prefers fabrication exactly below the new cutoff. -/
theorem send_iff (hp : 0 < e.price) (f k : ℝ) :
    e.price * k + r.penalty e f < e.gain f ↔ k < r.netCutoff e f := by
  rw [netCutoff, lt_div_iff₀ hp, lt_sub_iff_add_lt, mul_comm k]

/-- The reply rule is anticipated by senders, and voters forecast the resulting frequency. -/
def Equilibrium (f : ℝ) : Prop := f ∈ Icc (0 : ℝ) 1 ∧ e.cost.probBelow (r.netCutoff e f) = f

variable {r e}

theorem recovery_mono (h : e.Regular) (hs : 0 ≤ r.shift) :
    Monotone (r.recovery e) := by
  intro u v huv
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv h.votes)
    (sub_nonneg.mpr (monotone_probBelow _ (le_add_of_nonneg_right hs))))

theorem recovered_nonneg (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift) (f : ℝ) :
    0 ≤ r.recovered e f := by
  have h₀ (D : ValueDistribution) : 0 ≤ r.swing D e.ordinary :=
    sub_nonneg.mpr (monotone_probBelow _ (le_add_of_nonneg_right hs))
  have hu : 0 ≤ 1 - e.accepts f := sub_nonneg.mpr (e.search.probAtLeast_le_one _)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw) (h₀ _))
    (mul_nonneg (mul_nonneg h.votes hu) (h₀ _))

theorem recovered_mono (h : e.Regular) (hs : 0 ≤ r.shift) :
    MonotoneOn (r.recovered e) (Icc 0 1) :=
  fun _ hf _ hg hfg ↦ recovery_mono h hs (sub_le_sub_left
    (Election.accepts_antitone h.prior h.protection hf hg hfg) _)

/-- Higher anticipated fabrication raises the expected loss from a reply. -/
theorem penalty_mono (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift)
    (hp : 0 < r.price) : MonotoneOn (r.penalty e) (Icc 0 1) := by
  intro u hu v hv huv
  have hr := recovered_mono h hs hu hv huv
  exact mul_le_mul (monotone_probBelow _ (sub_le_sub_right
    (div_le_div_of_nonneg_right hr hp.le) _)) hr (recovered_nonneg h hw hs u) (probBelow_mem _ _).1

/-- As warnings lose credibility the sender both gains fewer votes and risks a larger loss. -/
theorem netCutoff_antitone (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift)
    (hp : 0 < r.price) : AntitoneOn (r.netCutoff e) (Icc 0 1) := by
  intro u hu v hv huv
  exact div_le_div_of_nonneg_right (sub_le_sub (e.gain_antitone h hu hv huv)
    (penalty_mono h hw hs hp hu hv huv)) h.funds.le

/-- The sender’s response discrepancy certifies the error even with a reply. -/
theorem abs_sub_le_residual (h : e.Regular) (hw : e.weight ≤ 1) (hs : 0 ≤ r.shift)
    (hp : 0 < r.price) {f g : ℝ} (hf : f ∈ Icc (0 : ℝ) 1) (hg : r.Equilibrium e g) :
    |f - g| ≤ |e.cost.probBelow (r.netCutoff e f) - f| :=
  e.cost.abs_sub_le_residual (netCutoff_antitone h hw hs hp) hf hg.1 hg.2

/-- Equilibrium frequency with a credible countercampaign. No density bound is needed
under the audience rule from the text. -/
theorem existsUnique_equilibrium (h : e.Regular) (hw : e.weight ≤ 1)
    (hs : 0 ≤ r.shift) (hp : 0 < r.price)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)]
    [NullSingletonClass (e.cost : Measure ℝ)] [NullSingletonClass (r.noise : Measure ℝ)] :
    ∃! f, r.Equilibrium e f := by
  obtain ⟨ha, hg⟩ := e.continuous_accepts_gain h.prior
  have hr : ContinuousOn (r.recovered e) (Icc (0 : ℝ) 1) :=
    continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub ha)).mul
      continuousOn_const)
  have hc : ContinuousOn (r.penalty e) (Icc (0 : ℝ) 1) :=
    ((continuous_probBelow _).comp_continuousOn
      ((hr.div_const _).sub continuousOn_const)).mul hr
  exact e.cost.existsUnique_probBelow_fixedPoint ((hg.sub hc).div_const e.price)
    (netCutoff_antitone h hw hs hp)

end Reply

end MathEconLibExamples.Hatred
