/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Countercampaign
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From individual choices to the sender's payoff

Use the product of the search-cost and income laws to count actual voters in the
harmless state. A voter decides whether to investigate by comparing expected costs
under optimal protection. Her vote then depends on the transfer and on her posterior.
A reply changes the payoffs of investigators and out-group voters only. We derive
the reply audience by subtracting vote totals with and without a reply.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Sections III.A and III.C, equation (2) and Proposition 5 in the
author's October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MathEconLib.ValueDistribution MeasureTheory Set

namespace MathEconLibExamples.Hatred

namespace Election

variable (e : Election)

/-- An in-group voter of type (verification cost, income) votes for redistribution
after a false warning. Verification reveals the harmless state. A countercampaign
makes electing the sender costly to investigators. Use w = 0 without a reply. -/
def proVoters (loss residual taxGap f w : ℝ) : Set (ℝ × ℝ) :=
  {v | let p := posterior e.q f
       let checks := v.1 + p * min (e.r + residual) loss + (1 - p) * min e.r 0 <
         min (e.r + p * residual) (p * loss)
       if checks then 0 < taxGap * (e.ordinary - v.2) + w
       else 0 < taxGap * (e.ordinary - v.2) - p * e.damage * (taxGap * e.base)}

/-- Independence makes the two rectangles for investigators and non-investigators
have product masses. Only the first rectangle changes when the opponent replies. -/
theorem proVoters_mass (w : ℝ) {loss residual taxGap f : ℝ}
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
      (e.proVoters loss residual taxGap f w) =
      (1 - e.accepts f) * e.income.probBelow (e.ordinary + w / taxGap) +
        e.accepts f * e.income.probBelow (e.threshold f) := by
  let t := searchCutoff e.q e.r f
  have hs : e.proVoters loss residual taxGap f w =
      (Iio t ×ˢ Iio (e.ordinary + w / taxGap)) ∪ (Ici t ×ˢ Iio (e.threshold f)) := by
    ext v
    simp only [proVoters, mem_ofPred_eq, search_iff e.q f e.r loss residual _ hr hu ht,
      Reply.receptive_iff hg, vote_iff hg, mem_union, mem_prod, mem_Iio, mem_Ici, threshold, t]
    by_cases h : v.1 < searchCutoff e.q e.r f
    · simp [h, h.not_ge]
    simp [h, le_of_not_gt h]
  have hd : Disjoint (Iio t ×ˢ Iio (e.ordinary + w / taxGap)) (Ici t ×ˢ Iio (e.threshold f)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le.mpr h₁.1) h₂.1
  rw [hs, measureReal_union hd (measurableSet_Ici.prod measurableSet_Iio),
    measureReal_prod_prod, measureReal_prod_prod, ← compl_Iio, measureReal_compl measurableSet_Iio,
    probReal_univ, ← probBelow_eq_measure_Iio, ← probBelow_eq_measure_Iio,
    ← probBelow_eq_measure_Iio, accepts, probBelow, sub_sub_cancel]

/-- Equation (2) counts the individually optimal votes before a reply. -/
theorem support_eq_measure (outside : ℝ) {loss residual taxGap f : ℝ}
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    e.support outside (e.accepts f) f =
      (1 - e.weight) * outside + e.weight *
        ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
          (e.proVoters loss residual taxGap f 0) := by
  rw [e.proVoters_mass 0 hr hu ht hg, zero_div, add_zero, support]

/-- Fraction of candidate types who prefer fabrication when voters check and vote
according to their individual expected payoffs. -/
def supply (outside loss residual taxGap f : ℝ) : ℝ :=
  (e.cost : Measure ℝ).real
    {k | 1 - e.support outside 0 f <
      1 - ((1 - e.weight) * outside + e.weight *
        ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
          (e.proVoters loss residual taxGap f 0)) - e.price * k}

/-- The cost cutoff reproduces the mass of types with a strict electoral incentive. -/
theorem response_eq_supply {loss residual taxGap f : ℝ} (outside : ℝ) (hp : 0 < e.price)
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    e.response f = e.supply outside loss residual taxGap f := by
  rw [supply, ← e.support_eq_measure outside hr hu ht hg]
  simp_rw [e.fabricate_iff hp outside f, response, probBelow_eq_measure_Iio]
  rfl

/-- If protection is worthwhile at the prior, it remains so after every warning. -/
theorem protection_of_prior {loss residual f : ℝ} (hq : e.q ∈ Ioc (0 : ℝ) 1) (hr : 0 ≤ e.r)
    (hprotect : e.r ≤ e.q * (loss - residual)) (hf : f ∈ Icc (0 : ℝ) 1) :
    e.r ≤ posterior e.q f * (loss - residual) ∧ e.r ≤ loss - residual := by
  have hl : 0 ≤ loss - residual := by nlinarith [hq.1]
  have hp := posterior_antitone hq hf (right_mem_Icc.mpr zero_le_one) hf.2
  rw [show posterior e.q 1 = e.q by simp [posterior]] at hp
  exact ⟨hprotect.trans (mul_le_mul_of_nonneg_right hp hl),
    hprotect.trans (mul_le_of_le_one_left hl hq.2)⟩

/-- Existence and uniqueness stated directly in terms of the individual decisions.
A sufficient uniform protection condition is to require protection to be worthwhile
even at the prior, the least credible warning. -/
theorem existsUnique_supply (h : e.Regular)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)]
    [NullSingletonClass (e.cost : Measure ℝ)] (outside : ℝ) {loss residual taxGap : ℝ}
    (hprotect : e.r ≤ e.q * (loss - residual)) (hg : 0 < taxGap) :
    ∃! f, f ∈ Icc (0 : ℝ) 1 ∧ e.supply outside loss residual taxGap f = f := by
  have he (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1) :
      e.response f = e.supply outside loss residual taxGap f := by
    obtain ⟨hu, ht⟩ := e.protection_of_prior h.prior h.protection hprotect hf
    exact e.response_eq_supply outside h.funds h.protection hu ht hg
  obtain ⟨f, hf, hu⟩ := e.existsUnique_equilibrium h
  exact ⟨f, ⟨hf.1, (he f hf.1).symm.trans hf.2⟩, fun g h' ↦
    hu g ⟨h'.1, (he g h'.1).trans h'.2⟩⟩

end Election

namespace Reply

variable (r : Reply) (e : Election)

/-- Votes for redistribution after a fabrication. The out-group already knows the
state. Its members and in-group investigators both respond to the extra cost w. -/
def ballots (loss residual taxGap f w : ℝ) : ℝ :=
  (1 - e.weight) * (r.outside : Measure ℝ).real {y | 0 < taxGap * (e.ordinary - y) + w} +
    e.weight * ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
      (e.proVoters loss residual taxGap f w)

variable {loss residual taxGap f w : ℝ}

private theorem ballots_eq (w : ℝ)
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    r.ballots e loss residual taxGap f w =
      (1 - e.weight) * r.outside.probBelow (e.ordinary + w / taxGap) +
      e.weight * ((1 - e.accepts f) * e.income.probBelow (e.ordinary + w / taxGap) +
        e.accepts f * e.income.probBelow (e.threshold f)) := by
  have ho : {y | 0 < taxGap * (e.ordinary - y) + w} = Iio (e.ordinary + w / taxGap) :=
    Set.ext fun _ ↦ receptive_iff hg _ _ _
  rw [ballots, ho, e.proVoters_mass w hr hu ht hg, ← probBelow_eq_measure_Iio]

/-- Under the behavior in Section III.C the difference in vote totals weights the
in-group swing by the fraction who investigate. Non-investigators cancel. -/
theorem recovered_eq_ballots (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) (hs : r.shift = w / taxGap) :
    r.ballots e loss residual taxGap f w - r.ballots e loss residual taxGap f 0 =
      r.recovered e f := by
  rw [r.ballots_eq e w hr hu ht hg, r.ballots_eq e 0 hr hu ht hg, zero_div, add_zero]
  unfold recovered recovery swing
  rw [hs]
  ring

/-- Candidates compare votes with and without the two campaigns. A sender anticipates
the fraction of opponents for whom the additional votes justify the cost of replying. -/
def supply (loss residual taxGap w f : ℝ) : ℝ :=
  let before := r.ballots e loss residual taxGap f 0
  let extra := r.ballots e loss residual taxGap f w - before
  let replies := (r.noise : Measure ℝ).real {a | r.price * (r.fixed + a) < extra}
  (e.cost : Measure ℝ).real {k | e.price * k + replies * extra <
    e.support (r.outside.probBelow e.ordinary) 0 f - before}

/-- The same equilibrium frequency solves the game expressed in individual payoffs.
This equivalence holds even at atoms, with both candidates declining to act at a tie. -/
theorem equilibrium_iff_supply (h : e.Regular) (hp : 0 < r.price)
    (hprotect : e.r ≤ e.q * (loss - residual)) (hg : 0 < taxGap) (hs : r.shift = w / taxGap) :
    r.Equilibrium e f ↔ f ∈ Icc (0 : ℝ) 1 ∧ r.supply e loss residual taxGap w f = f := by
  refine and_congr_right fun hf ↦ ?_
  obtain ⟨hu, ht⟩ := e.protection_of_prior h.prior h.protection hprotect hf
  have hb : r.ballots e loss residual taxGap f 0 =
      e.support (r.outside.probBelow e.ordinary) (e.accepts f) f := by
    rw [r.ballots_eq e 0 h.protection hu ht hg, zero_div, add_zero, Election.support]
  have hj : (r.noise : Measure ℝ).real {a | r.price * (r.fixed + a) < r.recovered e f} =
      r.noise.probBelow (r.trigger e f) := by
    simp_rw [r.reply_iff e hp f, probBelow_eq_measure_Iio]
    rfl
  unfold supply
  dsimp only
  rw [r.recovered_eq_ballots e h.protection hu ht hg hs, hb, e.gain_eq, hj, ← penalty]
  simp_rw [r.send_iff e h.funds f, probBelow_eq_measure_Iio]
  rfl

end Reply

end MathEconLibExamples.Hatred
