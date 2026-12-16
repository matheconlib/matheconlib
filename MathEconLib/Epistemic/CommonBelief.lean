/-
Copyright (c) 2026 Ben Eltschig, Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Eltschig, Ruiz Chen
-/
module

public import MathEconLib.Epistemic.Posterior

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination

/-!
# Approximate agreement under common `p`-belief

An agent with information partition `P` and prior `μ` *`p`-believes* an event `E` at `ω` when
the posterior of `E` at `ω` is at least `p`. An event is *evident `p`-belief* for the agent if
the agent `p`-believes it whenever it occurs. An event `C` is *common `p`-belief* at `ω` for a
family of agents if some event containing `ω`, the witness, is evident `p`-belief for every
agent and implies that every agent `p`-believes `C`.

Monderer and Samet introduce common `p`-belief as an approximation to common knowledge. Common
`1`-belief is still weaker than common knowledge, because belief ignores null states
(`MathEconLibExamples.Epistemic.CommonBeliefNotKnowledge`).

## Common belief and the common prior

Common `p`-belief does not refer to a common prior. `IsCommonBeliefAtWithPriors` gives each
agent `i` a prior `μ i`, and `IsCommonBeliefAt` is its specialization to a constant family. To
restrict attention to a group of agents, index by the subtype of its members: this restricts
both whose beliefs are required and whose reports form the joint announcement.

Under a common prior, Neeman's sharp bound says that posteriors of a measurable event that are
common `p`-belief at some state differ by at most `1 - p`. The module also gives the
`2 * (1 - p)` bound from the single-agent estimate. With two states, uninformative partitions
and full-support priors giving `E` probabilities `1/3` and `2/3`, the unequal reports are common
knowledge and common `1`-belief (`MathEconLibExamples.Epistemic.SeparatePriors`).

## Hypotheses and scope

In the bound, all partitions are measurable with parts of positive prior probability, the prior
need only be finite, and `0 < p`. The threshold must be positive: every event is `0`-believed
at every state (`belief_zero`), so every announcement is common `0`-belief, including ones that
are made at no state. Thresholds and posteriors are values in `ℝ≥0∞`; the bound is stated for
their real parts.

The bound is Theorem A in Section 4 of Monderer and Samet, stated there for a finite set of
agents and a probability prior, with thresholds and reports in `[0, 1]` and a witness that is an
event of the σ-algebra. Theorem 8.1 of Chen et al. assumes a finite nonempty family of agents,
`0 < p ≤ 1`, reports in `[0, 1]` and a measurable witness to common `p`-belief.
`abs_toReal_sub_le_of_measurableSet` is that statement without the finiteness and nonemptiness
assumptions and without the two upper bounds. The upper bounds follow from the remaining
hypotheses: a witness gives `p ≤ 1` when there is at least one agent, and at a positive
threshold each announced report is the agent's posterior at the state, hence at most one. As in
Appendix B of Chen et al., `IsCommonBeliefAt` allows any agent index type and an arbitrary
witness set, and `abs_toReal_sub_le_of_isCommonBeliefAt` is the bound in that generality.

The two witness hypotheses, an arbitrary witness and a measurable one, are equivalent for
countably many agents with countable measurable partitions: every witness `F` can be replaced by
the measurable witness `⋂ i, belief (P i) (μ i) p F`
(`isCommonBeliefAtWithPriors_iff_exists_measurableSet`). In general they differ, which is
why the proof of the unrestricted bound builds a measurable witness for each pair of agents
rather than one for the whole family. Let a fair coin select the all-zero or the all-one profile
in `{0, 1}^I` with the product σ-algebra, let agent `i` observe coordinate `i`, and let `E` be
the event that a fixed coordinate is zero. At the all-zero profile it is common `p`-belief among
a set `S` of agents, for every `0 < p ≤ 1`, that all of them report one; any witness contains
that profile and lies in `{w | ∀ i ∈ S, w i = 0}`. A measurable set depends on countably many
coordinates, so for uncountable `S` no witness is measurable, also after completing the prior.

## Main definitions

* `MathEconLib.Epistemic.belief`: the event that an agent `p`-believes a given event.
* `MathEconLib.Epistemic.IsEvidentBelief`: an event that an agent `p`-believes whenever it occurs.
* `MathEconLib.Epistemic.IsCommonBeliefAtWithPriors`: common `p`-belief of an event at a state,
  with a prior for each agent.
* `MathEconLib.Epistemic.IsCommonBeliefAt`: its specialization to a common prior.

## Main statements

* `MathEconLib.Epistemic.belief_belief`: the belief operator is idempotent at every threshold.
* `MathEconLib.Epistemic.isCommonBeliefAtWithPriors_iff_exists_measurableSet`: for countably
  many agents with countable measurable partitions, common `p`-belief has a measurable witness.
* `MathEconLib.Epistemic.IsEvidentBelief.abs_toReal_sub_le`: on an evident `p`-belief on which
  an agent's posterior of `E` is constantly `r`, the probability of `E` conditional on that event
  is within `1 - p` of `r`.
* `MathEconLib.Epistemic.abs_toReal_sub_le_one_sub_of_isCommonBeliefAt`: Neeman's sharp
  `1 - p` bound under a common prior.
* `MathEconLib.Epistemic.abs_toReal_sub_le_of_isCommonBeliefAt`: under a common prior,
  posteriors that are common `p`-belief differ by at most `2 * (1 - p)`.
* `MathEconLib.Epistemic.abs_toReal_sub_le_of_measurableSet`: the same bound from a measurable
  witness (Monderer and Samet, Theorem A; Chen et al., Theorem 8.1).

## References

Dov Monderer and Dov Samet (1989), *Approximating Common Knowledge with Common Beliefs*,
*Games and Economic Behavior* **1**(2), 170–190, Section 4, Theorem A.
[DOI: 10.1016/0899-8256(89)90017-1](https://doi.org/10.1016/0899-8256(89)90017-1).

Zvika Neeman (1996), *Approximating Agreeing to Disagree Results with Common p-Beliefs*,
*Games and Economic Behavior* **12**(1), 162–164.
[DOI: 10.1006/game.1996.0011](https://doi.org/10.1006/game.1996.0011).

Ruize Chen, Ben Eltschig, Scott Duke Kominers, Ken Ono, and Jujian Zhang (2026),
*We Can't Agree to Disagree, Formally: Aumann's Theorem and Assumption Accounting in Lean*,
Theorem 8.1 and Appendix B.
[DOI: 10.2139/ssrn.6837298](https://doi.org/10.2139/ssrn.6837298).

## Provenance

Ported from the `AgreeToDisagree` Lean development
(<https://github.com/AxiomMath/AgreeToDisagree>), file
`AgreeToDisagree/AgreeToDisagreeBeliefs.lean`, Copyright (c) 2026 Axiom Math, released under
the MIT License; its notice is reproduced in `docs/licenses/AgreeToDisagree-MIT.txt`. The
definitions and the main statement are from that development; its proofs were generated by
AxiomProver and are restructured here.
-/

@[expose] public section

open MeasureTheory Set Setoid
open scoped ENNReal

namespace MathEconLib.Epistemic

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The event that an agent with information partition `P` and prior `μ` `p`-believes `E`:
the states at which the posterior of `E` is at least `p`. -/
def belief (P : Partitions Ω) (μ : Measure Ω) (p : ℝ≥0∞) (E : Set Ω) : Set Ω :=
  {ω | p ≤ posterior P μ E ω}

/-- An event `E` is an evident `p`-belief for an agent with information partition `P` and prior
`μ` if the agent `p`-believes `E` whenever `E` occurs. -/
def IsEvidentBelief (P : Partitions Ω) (μ : Measure Ω) (p : ℝ≥0∞) (E : Set Ω) : Prop :=
  E ⊆ belief P μ p E

/-- An event `C` is a common `p`-belief at `ω` for agents with information partitions `P i` and
priors `μ i` if some event `F` containing `ω` is an evident `p`-belief for every agent and every
agent `p`-believes `C` throughout `F`.

The priors are not assumed equal, the index type is arbitrary and the witness `F` is an
arbitrary set. For a group of agents, index by the subtype of its members. -/
def IsCommonBeliefAtWithPriors (P : ι → Partitions Ω) (μ : ι → Measure Ω) (p : ℝ≥0∞)
    (C : Set Ω) (ω : Ω) : Prop :=
  ∃ F : Set Ω, ω ∈ F ∧ (∀ i, IsEvidentBelief (P i) (μ i) p F) ∧
    ∀ i, F ⊆ belief (P i) (μ i) p C

/-- Unfolds `IsCommonBeliefAtWithPriors`. -/
lemma isCommonBeliefAtWithPriors_iff {P : ι → Partitions Ω} {μ : ι → Measure Ω} {p : ℝ≥0∞}
    {C : Set Ω} {ω : Ω} :
    IsCommonBeliefAtWithPriors P μ p C ω ↔
      ∃ F : Set Ω, ω ∈ F ∧ (∀ i, IsEvidentBelief (P i) (μ i) p F) ∧
        ∀ i, F ⊆ belief (P i) (μ i) p C :=
  Iff.rfl

/-- An event `C` is a common `p`-belief at `ω` for agents with information partitions `P i` and
common prior `μ` if some event `E` containing `ω` is an evident `p`-belief for every agent and
every agent `p`-believes `C` throughout `E`. This is `IsCommonBeliefAtWithPriors` for the
constant family of priors. The index type is arbitrary and the witness `E` need not be
measurable; see `isCommonBeliefAtWithPriors_iff_exists_measurableSet` for when a measurable
witness exists. -/
def IsCommonBeliefAt (P : ι → Partitions Ω) (μ : Measure Ω) (p : ℝ≥0∞) (C : Set Ω) (ω : Ω) :
    Prop :=
  IsCommonBeliefAtWithPriors P (fun _ ↦ μ) p C ω

/-- Unfolds `IsCommonBeliefAt`. -/
lemma isCommonBeliefAt_iff {P : ι → Partitions Ω} {μ : Measure Ω} {p : ℝ≥0∞} {C : Set Ω}
    {ω : Ω} :
    IsCommonBeliefAt P μ p C ω ↔
      ∃ E : Set Ω, ω ∈ E ∧ (∀ i, IsEvidentBelief (P i) μ p E) ∧ ∀ i, E ⊆ belief (P i) μ p C :=
  Iff.rfl

/-- Common `p`-belief under a common prior is common `p`-belief for the constant family of
priors. -/
lemma isCommonBeliefAtWithPriors_const {P : ι → Partitions Ω} {μ : Measure Ω} {p : ℝ≥0∞}
    {C : Set Ω} {ω : Ω} :
    IsCommonBeliefAtWithPriors P (fun _ ↦ μ) p C ω ↔ IsCommonBeliefAt P μ p C ω :=
  Iff.rfl

/-- Arithmetic for one part `s`, writing `m`, `a`, `e`, `e'` for the probabilities of `s`,
`A ∩ s`, `E ∩ A ∩ s` and `(E ∩ s) \ A`. -/
private lemma abs_mul_sub_le_on_part {m a e e' r p : ℝ} (hm : 0 < m) (he : 0 ≤ e)
    (hea : e ≤ a) (he' : 0 ≤ e') (hae' : a + e' ≤ m) (hr : r * m = e + e') (hp : p * m ≤ a) :
    |r * a - e| ≤ (1 - p) * a := by
  have ha : 0 ≤ a := he.trans hea
  have key : (r * a - e) * m = a * e' - e * (m - a) := by linear_combination a * hr
  have hpa := mul_le_mul_of_nonneg_left hp ha
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ hm <;> rw [key]
  · nlinarith [mul_nonneg ha he', mul_le_mul_of_nonneg_right hea (by linarith : 0 ≤ m - a)]
  · nlinarith [mul_le_mul_of_nonneg_left (by linarith : e' ≤ m - a) ha,
      mul_nonneg he (by linarith : 0 ≤ m - a)]

/-- Summing per-part bounds `|r * a i - e i| ≤ c * a i`. -/
private lemma abs_mul_tsum_sub_tsum_le {β : Type*} {a e : β → ℝ} {r c : ℝ} (ha : Summable a)
    (he : Summable e) (h : ∀ i, |r * a i - e i| ≤ c * a i) :
    |r * ∑' i, a i - ∑' i, e i| ≤ c * ∑' i, a i := by
  have hsub := (ha.mul_left r).sub he
  rw [← tsum_mul_left, ← (ha.mul_left r).tsum_sub he, ← tsum_mul_left]
  calc |∑' i, (r * a i - e i)| ≤ ∑' i, |r * a i - e i| :=
        norm_tsum_le_tsum_norm (f := fun i ↦ r * a i - e i) hsub.abs
    _ ≤ ∑' i, c * a i := hsub.abs.tsum_le_tsum h (ha.mul_left c)

section SingleAgent

variable {P : Partitions Ω} {μ : Measure Ω} {p r : ℝ≥0∞} {A C E X Y : Set Ω} {ω : Ω}

/-- Unfolds membership in `belief`. -/
@[simp]
lemma mem_belief : ω ∈ belief P μ p E ↔ p ≤ posterior P μ E ω := Iff.rfl

/-- Unfolds `IsEvidentBelief`. -/
lemma isEvidentBelief_iff : IsEvidentBelief P μ p E ↔ E ⊆ belief P μ p E := Iff.rfl

/-- Belief is monotone: `p`-believing an event implies `p`-believing every larger event. -/
lemma belief_mono (P : Partitions Ω) (μ : Measure Ω) (p : ℝ≥0∞) (hXY : X ⊆ Y) :
    belief P μ p X ⊆ belief P μ p Y :=
  fun _ hω ↦ (mem_belief.1 hω).trans (posterior_mono hXY)

/-- The belief event is the union of the parts on which the posterior is at least `p`. -/
lemma belief_eq_biUnion (μ : Measure Ω) (p : ℝ≥0∞) (X : Set Ω) :
    belief P μ p X = ⋃ s ∈ {s : Set Ω | s ∈ P ∧ p ≤ μ (X ∩ s) / μ s}, s := by
  ext ω
  simp only [mem_belief, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun hω ↦ ⟨P.partOf ω, ⟨P.partOf_mem ω, hω⟩, P.mem_partOf_self ω⟩, ?_⟩
  rintro ⟨s, ⟨hs, hps⟩, hωs⟩
  rwa [posterior_eq_of_mem hs hωs]

/-- For a countable measurable partition, every belief event is measurable. The event `X` need
not be measurable. -/
lemma measurableSet_belief (hP : P.Measurable) (hPc : (P : Set (Set Ω)).Countable)
    (μ : Measure Ω) (p : ℝ≥0∞) (X : Set Ω) : MeasurableSet (belief P μ p X) :=
  measurableSet_preimage_posterior hP hPc μ X (Ici p)

/-- Every event is `0`-believed at every state. -/
@[simp]
lemma belief_zero (P : Partitions Ω) (μ : Measure Ω) (X : Set Ω) : belief P μ 0 X = univ :=
  eq_univ_of_forall fun _ ↦ mem_belief.2 bot_le

/-- An agent who `p`-believes `X` for some `0 < p` considers `X` possible: `X` meets the agent's
part. -/
lemma inter_partOf_nonempty_of_mem_belief (hp : 0 < p) (hω : ω ∈ belief P μ p X) :
    (X ∩ P.partOf ω).Nonempty :=
  nonempty_of_measure_ne_zero (ENNReal.div_pos_iff.1 (hp.trans_le hω)).1

/-- For `0 < p`, `p`-believing that one `p`-believes `X` implies `p`-believing `X`. -/
lemma belief_belief_subset (hp : 0 < p) (X : Set Ω) :
    belief P μ p (belief P μ p X) ⊆ belief P μ p X := fun ω hω ↦ by
  obtain ⟨ω', hω'X, hω'⟩ := inter_partOf_nonempty_of_mem_belief hp hω
  exact (mem_belief.1 hω'X).trans_eq (posterior_eq_posterior_of_mem_partOf hω')

/-- **Belief is idempotent**: an agent `p`-believes that it `p`-believes `X` exactly when it
`p`-believes `X`. This holds for every threshold and every measure. At a positive threshold, the
part of a believing state has positive finite mass and lies inside the belief event. -/
@[simp]
lemma belief_belief (P : Partitions Ω) (μ : Measure Ω) (p : ℝ≥0∞) (X : Set Ω) :
    belief P μ p (belief P μ p X) = belief P μ p X := by
  obtain rfl | hp := eq_zero_or_pos p
  · simp
  refine (belief_belief_subset hp X).antisymm fun ω hω ↦ ?_
  have hl : p ≤ posterior P μ X ω := hω
  obtain ⟨h0, hfin⟩ := ENNReal.div_pos_iff.1 (hp.trans_le hl)
  have hcell : P.partOf ω ⊆ belief P μ p X := fun _ hw ↦
    mem_belief.2 (hl.trans_eq (posterior_eq_posterior_of_mem_partOf hw).symm)
  rw [mem_belief, posterior, inter_eq_right.2 hcell, ENNReal.div_self
    (fun h ↦ h0 (measure_mono_null inter_subset_right h)) hfin]
  exact hl.trans posterior_le_one

/-- For `0 < p`, an agent who `p`-believes that the posterior of `E` is `r` has posterior `r`. -/
lemma posterior_eq_of_mem_belief (hp : 0 < p)
    (hω : ω ∈ belief P μ p {ω' | posterior P μ E ω' = r}) : posterior P μ E ω = r := by
  obtain ⟨ω', hω'r, hω'⟩ := inter_partOf_nonempty_of_mem_belief hp hω
  exact (posterior_eq_posterior_of_mem_partOf hω').symm.trans hω'r

/-- For `0 < p`, an evident `p`-belief that occurs has positive probability. -/
lemma IsEvidentBelief.measure_pos (hA : IsEvidentBelief P μ p A) (hp : 0 < p) (hω : ω ∈ A) :
    0 < μ A :=
  pos_iff_ne_zero.2 fun h ↦
    (ENNReal.div_pos_iff.1 (hp.trans_le (hA hω))).1 (measure_mono_null inter_subset_left h)

/-- The bound of `IsEvidentBelief.abs_toReal_sub_le` on a single part, scaled by the probability
of `A` on that part. -/
private lemma abs_mul_sub_le_of_mem [IsFiniteMeasure μ] (hpos : ∀ s ∈ P, 0 < μ s)
    (hA : MeasurableSet A) (hev : IsEvidentBelief P μ p A)
    (hr : ∀ ω ∈ A, posterior P μ E ω = r) {s : Set Ω} (hs : s ∈ P) :
    |r.toReal * (μ (A ∩ s)).toReal - (μ (E ∩ A ∩ s)).toReal| ≤
      (1 - p.toReal) * (μ (A ∩ s)).toReal := by
  obtain h | ⟨ω, hωA, hωs⟩ := (A ∩ s).eq_empty_or_nonempty
  · simp [h, inter_assoc]
  have hμs := (hpos s hs).ne'
  have hEs : μ (E ∩ s) = r * μ s := by
    rw [← hr ω hωA, posterior_eq_of_mem hs hωs,
      ENNReal.div_mul_cancel hμs (measure_ne_top μ s)]
  have hAs : p * μ s ≤ μ (A ∩ s) := by
    have := hev hωA
    rw [mem_belief, posterior_eq_of_mem hs hωs] at this
    exact (ENNReal.le_div_iff_mul_le (.inl hμs) (.inl (measure_ne_top μ s))).1 this
  have hdecE : μ (E ∩ A ∩ s) + μ ((E ∩ s) \ A) = μ (E ∩ s) := by
    rw [inter_right_comm]
    exact measure_inter_add_sdiff _ hA
  have hdecs : μ (A ∩ s) + μ (s \ A) = μ s := by
    rw [inter_comm]
    exact measure_inter_add_sdiff _ hA
  refine abs_mul_sub_le_on_part (e' := (μ ((E ∩ s) \ A)).toReal)
    (ENNReal.toReal_pos hμs (measure_ne_top μ s)) ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩))
    ENNReal.toReal_nonneg ?_ ?_ ?_
  · rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    refine ENNReal.toReal_mono (measure_ne_top μ s) (hdecs ▸ add_le_add_right ?_ _)
    exact measure_mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  · rw [← ENNReal.toReal_mul, ← hEs, ← hdecE,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top μ _) hAs

/-- Let `A` be a measurable evident `p`-belief of positive probability for an agent with a
measurable information partition `P` into parts of positive probability. If the agent's
posterior of a measurable event `E` is `r` throughout `A`, then the probability of `E`
conditional on `A` is within `1 - p` of `r`. -/
theorem IsEvidentBelief.abs_toReal_sub_le [IsFiniteMeasure μ] (hAev : IsEvidentBelief P μ p A)
    (hP : P.Measurable) (hpos : ∀ s ∈ P, 0 < μ s) (hA : MeasurableSet A) (hAmu : 0 < μ A)
    (hE : MeasurableSet E) (hAR : ∀ ω ∈ A, posterior P μ E ω = r) :
    |r.toReal - (μ (E ∩ A) / μ A).toReal| ≤ 1 - p.toReal := by
  have hc := Partitions.countable_of_measure_pos hP hpos
  have hμA := Partitions.measure_eq_tsum_inter μ hP hc hA
  have hμEA := Partitions.measure_eq_tsum_inter μ hP hc (hE.inter hA)
  have key := abs_mul_tsum_sub_tsum_le (r := r.toReal) (c := 1 - p.toReal)
    (ENNReal.summable_toReal (hμA ▸ measure_ne_top μ A))
    (ENNReal.summable_toReal (hμEA ▸ measure_ne_top μ _))
    fun s ↦ abs_mul_sub_le_of_mem hpos hA hAev hAR s.2
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _, ← hμA,
    ← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _, ← hμEA] at key
  have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos hAmu.ne' (measure_ne_top μ A)
  rw [ENNReal.toReal_div, show r.toReal - (μ (E ∩ A)).toReal / (μ A).toReal =
      (r.toReal * (μ A).toReal - (μ (E ∩ A)).toReal) / (μ A).toReal by field_simp,
    abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact key

end SingleAgent

/-- **Measurable witnesses.** For countably many agents with countable measurable partitions,
common `p`-belief at `ω` is witnessed by a measurable set: any witness `F` can be replaced by
`⋂ i, belief (P i) (μ i) p F`. This holds at every threshold and for separate priors. For
uncountably many agents a measurable witness need not exist; see the module docstring. -/
theorem isCommonBeliefAtWithPriors_iff_exists_measurableSet [Countable ι]
    {P : ι → Partitions Ω} {μ : ι → Measure Ω} (hP : ∀ i, (P i).Measurable)
    (hc : ∀ i, (P i : Set (Set Ω)).Countable) {p : ℝ≥0∞} {C : Set Ω} {ω : Ω} :
    IsCommonBeliefAtWithPriors P μ p C ω ↔
      ∃ A : Set Ω, MeasurableSet A ∧ ω ∈ A ∧ (∀ i, IsEvidentBelief (P i) (μ i) p A) ∧
        ∀ i, A ⊆ belief (P i) (μ i) p C := by
  refine ⟨fun ⟨F, hω, hev, hbel⟩ ↦ ?_, fun ⟨A, _, hω, hev, hbel⟩ ↦ ⟨A, hω, hev, hbel⟩⟩
  have hFA : F ⊆ ⋂ i, belief (P i) (μ i) p F := fun _ hw ↦ mem_iInter.2 fun i ↦ hev i hw
  refine ⟨⋂ i, belief (P i) (μ i) p F,
    .iInter fun i ↦ measurableSet_belief (hP i) (hc i) (μ i) p F, hFA hω,
    fun i _ hw ↦ belief_mono _ _ _ hFA (mem_iInter.1 hw i), fun i w hw ↦ ?_⟩
  rw [← belief_belief]
  exact belief_mono _ _ _ (hbel i) (mem_iInter.1 hw i)

/-- **Approximate agreement under common `p`-belief** (Monderer and Samet). Let agents indexed by
`ι` have measurable information partitions `P i` with parts of positive probability under a
common prior `μ`, let `E` be a measurable event and `0 < p`. If it is common `p`-belief at `ω`
that each agent `i`'s posterior of `E` is `r i`, then any two of these posteriors differ by at
most `2 * (1 - p)`.

The index type is arbitrary and the witness to common `p`-belief need not be measurable (Chen
et al., Appendix B): the proof builds a measurable witness for each pair of agents. The common
prior is needed; common `p`-belief itself is defined for separate priors by
`IsCommonBeliefAtWithPriors`, and the bound fails there. -/
theorem abs_toReal_sub_le_of_isCommonBeliefAt {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ι → Partitions Ω}
    (hP : ∀ i, (P i).Measurable) (hpos : ∀ i, ∀ s ∈ P i, 0 < μ s)
    {E : Set Ω} (hE : MeasurableSet E) (ω : Ω) {p : ℝ≥0∞} (hp : 0 < p) {r : ι → ℝ≥0∞}
    (h : IsCommonBeliefAt P μ p {ω | ∀ i, posterior (P i) μ E ω = r i} ω) :
    ∀ i j, |(r i).toReal - (r j).toReal| ≤ 2 * (1 - p.toReal) := by
  intro i j
  obtain ⟨A₀, hωA₀, hev, hbel⟩ := h
  -- `A` is a measurable event containing `A₀` that is an evident `p`-belief for `i` and `j`.
  let A := belief (P i) μ p A₀ ∩ belief (P j) μ p A₀
  have hA : MeasurableSet A :=
    (measurableSet_belief (hP i) (Partitions.countable_of_measure_pos (hP i) (hpos i)) μ p A₀).inter
      (measurableSet_belief (hP j) (Partitions.countable_of_measure_pos (hP j) (hpos j)) μ p A₀)
  have hA₀A : A₀ ⊆ A := fun _ h ↦ ⟨hev i h, hev j h⟩
  have hevi : IsEvidentBelief (P i) μ p A := fun _ h ↦ belief_mono _ _ _ hA₀A h.1
  have hevj : IsEvidentBelief (P j) μ p A := fun _ h ↦ belief_mono _ _ _ hA₀A h.2
  have hC : ∀ k, {ω | ∀ i, posterior (P i) μ E ω = r i} ⊆ {ω | posterior (P k) μ E ω = r k} :=
    fun k _ h ↦ h k
  have hpost : ∀ k, ∀ ω' ∈ belief (P k) μ p A₀, posterior (P k) μ E ω' = r k := fun k ω' h ↦
    posterior_eq_of_mem_belief hp <| belief_mono _ _ _ (hC k) <|
      belief_belief_subset hp _ (belief_mono _ _ _ (hbel k) h)
  have hAμ : 0 < μ A := hevi.measure_pos hp (hA₀A hωA₀)
  have hi := hevi.abs_toReal_sub_le (hP i) (hpos i) hA hAμ hE fun ω' h ↦ hpost i ω' h.1
  have hj := hevj.abs_toReal_sub_le (hP j) (hpos j) hA hAμ hE fun ω' h ↦ hpost j ω' h.2
  rw [abs_sub_comm] at hj
  linarith [abs_sub_le (r i).toReal (μ (E ∩ A) / μ A).toReal (r j).toReal]

/-- **Approximate agreement from a measurable witness** (Monderer and Samet, Section 4,
Theorem A; Chen et al., Theorem 8.1). Let agents have measurable information partitions `P i`
with parts of positive probability under a common prior `μ`, let `E` be a measurable event and
`0 < p`. Let `A` be a measurable event containing `ω` that is an evident `p`-belief for every
agent and on which every agent `p`-believes that each agent `i`'s posterior of `E` is `r i`.
Then any two of these posteriors differ by at most `2 * (1 - p)`.

This is the paper-facing form of `abs_toReal_sub_le_of_isCommonBeliefAt`, which takes an
arbitrary witness. The two witness hypotheses are equivalent for countably many agents, by
`isCommonBeliefAtWithPriors_iff_exists_measurableSet`: partitions into parts of positive
probability are countable.

The sources also assume a probability prior, a finite set of agents (in Theorem 8.1, finite and
nonempty), `p ≤ 1` and reports `r i` at most one. The bound uses only that the prior is finite,
and neither finiteness nor nonemptiness of the set of agents. The two upper bounds follow from
the hypotheses here: the witness gives `p ≤ 1` when there is at least one agent, and since
`0 < p` each announced report `r i` is agent `i`'s posterior of `E` at `ω`, hence at most one.

Monderer and Samet also allow `p = 0`, where the bound is trivial for reports in `[0, 1]`. Here
`0 < p` is needed because the reports are not assumed bounded. -/
theorem abs_toReal_sub_le_of_measurableSet {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ι → Partitions Ω}
    (hP : ∀ i, (P i).Measurable) (hpos : ∀ i, ∀ s ∈ P i, 0 < μ s)
    {E : Set Ω} (hE : MeasurableSet E) {ω : Ω} {p : ℝ≥0∞} (hp : 0 < p) {r : ι → ℝ≥0∞}
    {A : Set Ω} (_hA : MeasurableSet A) (hω : ω ∈ A) (hev : ∀ i, IsEvidentBelief (P i) μ p A)
    (hbel : ∀ i, A ⊆ belief (P i) μ p {ω | ∀ i, posterior (P i) μ E ω = r i}) :
    ∀ i j, |(r i).toReal - (r j).toReal| ≤ 2 * (1 - p.toReal) :=
  abs_toReal_sub_le_of_isCommonBeliefAt hP hpos hE ω hp ⟨A, hω, hev, hbel⟩

/-! ### Neeman's sharp bound -/

/-- Bounds for posteriors on a union of information cells give bounds for the mass of an event
inside that union. -/
private lemma measure_inter_bounds_of_posterior_bounds {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Partitions Ω} (hP : P.Measurable) (hpos : ∀ s ∈ P, 0 < μ s)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hcell : ∀ x ∈ A, P.partOf x ⊆ A) {l u : ℝ≥0∞}
    (h : ∀ x ∈ A, l ≤ posterior P μ E x ∧ posterior P μ E x ≤ u) :
    l * μ A ≤ μ (E ∩ A) ∧ μ (E ∩ A) ≤ u * μ A := by
  have hc := Partitions.countable_of_measure_pos hP hpos
  have hpart (s : P) :
      l * μ (A ∩ s) ≤ μ ((E ∩ A) ∩ s) ∧ μ ((E ∩ A) ∩ s) ≤ u * μ (A ∩ s) := by
    rw [inter_assoc]
    obtain hs | ⟨x, hxA, hxs⟩ := (A ∩ (s : Set Ω)).eq_empty_or_nonempty
    · simp [hs]
    have hsA : (s : Set Ω) ⊆ A := by
      simpa only [P.partOf_eq_of_mem s.2 hxs] using hcell x hxA
    have hx := h x hxA
    rw [posterior_eq_of_mem s.2 hxs] at hx
    have hs₀ := (hpos s s.2).ne'
    have hsfin := measure_ne_top μ s
    rw [inter_eq_right.2 hsA]
    exact ⟨(ENNReal.le_div_iff_mul_le (.inl hs₀) (.inl hsfin)).1 hx.1,
      (ENNReal.div_le_iff hs₀ hsfin).1 hx.2⟩
  rw [Partitions.measure_eq_tsum_inter μ hP hc hA,
    Partitions.measure_eq_tsum_inter μ hP hc (hE.inter hA), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun s ↦ (hpart s).1, tsum_le_tsum fun s ↦ (hpart s).2⟩

/-- When `B` occupies at least a fraction `p` of `A`, the probability of `E` conditional on `A`
lies in an interval of width `1 - p` determined by the probability conditional on `B`. -/
private lemma report_bounds_of_overlap {μ : Measure Ω} [IsFiniteMeasure μ] {A B E : Set Ω}
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hμB : 0 < μ B) {p r : ℝ≥0∞}
    (hpB : p * μ A ≤ μ B) (hr : μ (E ∩ A) = r * μ A) :
    p.toReal * (μ.real (E ∩ B) / μ.real B) ≤ r.toReal ∧
      r.toReal ≤ p.toReal * (μ.real (E ∩ B) / μ.real B) + (1 - p.toReal) := by
  have hb : 0 < μ.real B := ENNReal.toReal_pos hμB.ne' (measure_ne_top μ B)
  have ha : 0 < μ.real A := hb.trans_le (measureReal_mono hBA)
  have hpB' : p.toReal * μ.real A ≤ μ.real B := by
    rw [measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top μ B) hpB
  have hrA : μ.real (E ∩ A) = r.toReal * μ.real A := by
    simp only [measureReal_def, hr, ENNReal.toReal_mul]
  set q := μ.real (E ∩ B) / μ.real B
  have hq₀ : 0 ≤ q := div_nonneg measureReal_nonneg hb.le
  have hq₁ : q ≤ 1 := (div_le_one hb).2 (measureReal_mono inter_subset_right)
  have hqB : q * μ.real B = μ.real (E ∩ B) := div_mul_cancel₀ _ hb.ne'
  have hlo : μ.real (E ∩ B) ≤ μ.real (E ∩ A) :=
    measureReal_mono (inter_subset_inter_right E hBA)
  have hsplitA := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  rw [inter_eq_right.2 hBA] at hsplitA
  have hsplitE := measureReal_inter_add_sdiff (μ := μ) (s := E ∩ A) hB
  rw [inter_assoc, inter_eq_right.2 hBA] at hsplitE
  have hrest : μ.real ((E ∩ A) \ B) ≤ μ.real (A \ B) :=
    measureReal_mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩
  constructor <;> apply le_of_mul_le_mul_right _ ha
  · nlinarith only [hrA, hqB, hlo, mul_le_mul_of_nonneg_right hpB' hq₀]
  · nlinarith only [hrA, hqB, hsplitA, hsplitE, hrest,
      mul_le_mul_of_nonneg_right hpB' (sub_nonneg.mpr hq₁)]

/-- **Neeman's sharp approximate agreement theorem.** Under a common finite prior, if a profile
of posteriors of a measurable event is common `p`-belief at a state, any two reports differ by at
most `1 - p`. Here `p` is positive and every information partition is measurable with
positive-mass cells.

For each pair, intersect the two agents' measurable belief events of the original witness. The
overlap has at least fraction `p` of each belief event's mass, and its conditional probability
defines an interval of width `1 - p` containing both reports. -/
theorem abs_toReal_sub_le_one_sub_of_isCommonBeliefAt {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ι → Partitions Ω} (hP : ∀ i, (P i).Measurable) (hpos : ∀ i, ∀ s ∈ P i, 0 < μ s)
    {E : Set Ω} (hE : MeasurableSet E) (ω : Ω) {p : ℝ≥0∞} (hp : 0 < p) {r : ι → ℝ≥0∞}
    (h : IsCommonBeliefAt P μ p {x | ∀ k, posterior (P k) μ E x = r k} ω) :
    ∀ i j, |(r i).toReal - (r j).toReal| ≤ 1 - p.toReal := by
  intro i j
  obtain ⟨W, hω, hev, hbel⟩ := h
  let F k := belief (P k) μ p W
  have hF (k : ι) : MeasurableSet (F k) :=
    measurableSet_belief (hP k) (Partitions.countable_of_measure_pos (hP k) (hpos k)) μ p W
  have hcell (k : ι) : ∀ x ∈ F k, (P k).partOf x ⊆ F k :=
    fun _ hx _ hy ↦ (mem_belief.1 hx).trans_eq (posterior_eq_posterior_of_mem_partOf hy).symm
  have hreport (k : ι) : ∀ x ∈ F k, posterior (P k) μ E x = r k := by
    intro x hx
    have hsub : {y | ∀ l, posterior (P l) μ E y = r l} ⊆
        {y | posterior (P k) μ E y = r k} := fun _ hy ↦ hy k
    apply posterior_eq_of_mem_belief hp
    apply belief_mono _ _ _ hsub
    rw [← belief_belief]
    exact belief_mono _ _ _ (hbel k) hx
  have hmass (k : ι) : μ (E ∩ F k) = r k * μ (F k) := by
    have hb := measure_inter_bounds_of_posterior_bounds (hP k) (hpos k) (hF k) hE (hcell k)
      fun x hx ↦ ⟨(hreport k x hx).ge, (hreport k x hx).le⟩
    exact hb.2.antisymm hb.1
  have hoverlap (k l : ι) : p * μ (F k) ≤ μ (F l ∩ F k) := by
    exact (measure_inter_bounds_of_posterior_bounds (hP k) (hpos k) (hF k) (hF l) (hcell k)
      fun _ hx ↦ ⟨belief_mono _ _ _ (hev l) hx, posterior_le_one⟩).1
  have hμ : 0 < μ (F i ∩ F j) :=
    ((hev i).measure_pos hp hω).trans_le (measure_mono fun _ hx ↦ ⟨hev i hx, hev j hx⟩)
  have hB := (hF i).inter (hF j)
  have hi := report_bounds_of_overlap hB inter_subset_left hμ
    (inter_comm (F i) (F j) ▸ hoverlap i j) (hmass i)
  have hj := report_bounds_of_overlap hB inter_subset_right hμ (hoverlap j i) (hmass j)
  rw [abs_le]
  constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2]

end MathEconLib.Epistemic
