/-
Copyright (c) 2026 Ben Eltschig, Jujian Zhang, Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Eltschig, Jujian Zhang, Ruiz Chen
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.SetoidPartition
public import Mathlib.Probability.ConditionalProbability

/-!
# Posterior probabilities under an information partition

An agent's information is a partition `P : Setoid.Partitions Ω` of the state space: at the true
state `ω` the agent learns the part `P.partOf ω` and nothing more. A prior `μ` then gives the
agent's posterior probability of an event `E` at `ω`, namely `μ (E ∩ P.partOf ω) / μ (P.partOf ω)`.

`posterior` is a total ratio: `ℝ≥0∞` division defines it for every measure, every set `E` and
every state, with no hypotheses. It reads as the conditional probability of `E` given the
agent's part when `E` is measurable and the part is measurable with positive finite mass
(`posterior_eq_cond`, `posterior_univ`). On a part of mass zero or infinity the ratio is zero,
and for a set `E` that is not measurable the numerator is an outer measure.

The lemmas do not assume that reading; each states the hypotheses it uses. The measurability
lemmas assume a countable measurable partition and nothing about the measure or the event. The
aggregation identity `measure_inter_partOf_eq_mul_of_le` is free of division and assumes neither
positive mass nor a finite measure. The quotient form
`posterior_eq_of_le_of_measure_partOf_ne_zero` needs positive finite mass only for the coarser
part, and `posterior_eq_of_le` assumes a finite prior and parts of positive mass, not a
probability measure.

## Main definitions

* `MathEconLib.Epistemic.posterior`: an agent's posterior probability of an event at a state.

## Main statements

* `MathEconLib.Epistemic.posterior_eq_cond`: on a measurable part, the posterior is the value
  of Mathlib's conditional measure `μ[E | P.partOf ω]`.
* `MathEconLib.Epistemic.posterior_univ`: on a part of positive finite mass, the posterior of
  the whole space is one.
* `MathEconLib.Epistemic.measurableSet_preimage_posterior`: for a countable measurable
  partition, every set of states defined by the value of a posterior is measurable.
* `MathEconLib.Epistemic.measure_inter_partOf_eq_mul_of_le`: aggregation over the parts of a
  finer partition, before division and without positivity.
* `MathEconLib.Epistemic.posterior_eq_of_le`: if a finer partition's posterior of `E` is `q`
  throughout a part of a coarser partition, the coarser partition's posterior there is `q`.

## References

Ruize Chen, Ben Eltschig, Scott Duke Kominers, Ken Ono, and Jujian Zhang (2026),
*We Can't Agree to Disagree, Formally: Aumann's Theorem and Assumption Accounting in Lean*,
Lemma 3.3 (aggregation over information cells).
[DOI: 10.2139/ssrn.6837298](https://doi.org/10.2139/ssrn.6837298).

## Provenance

Adapted from the `AgreeToDisagree` Lean development
(<https://github.com/AxiomMath/AgreeToDisagree>), Copyright (c) 2026 Axiom Math, released under
the MIT License; its notice is reproduced in `docs/licenses/AgreeToDisagree-MIT.txt`.
-/

@[expose] public section

open MeasureTheory Set Setoid
open scoped ENNReal ProbabilityTheory

namespace MathEconLib.Epistemic

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Partitions Ω} {μ : Measure Ω}
  {E s : Set Ω} {ω : Ω}

/-- The posterior probability of the event `E` at the state `ω` for an agent with information
partition `P` and prior `μ`: the prior probability of `E` within the part of `P` containing `ω`,
relative to the probability of that part. This is a total ratio in `ℝ≥0∞`: on a part of mass
zero or infinity it is zero and not a conditional probability. -/
noncomputable def posterior (P : Partitions Ω) (μ : Measure Ω) (E : Set Ω) (ω : Ω) : ℝ≥0∞ :=
  μ (E ∩ P.partOf ω) / μ (P.partOf ω)

/-- The posterior at a state is computed from the part of the partition that contains it. -/
lemma posterior_eq_of_mem (hs : s ∈ P) (hω : ω ∈ s) :
    posterior P μ E ω = μ (E ∩ s) / μ s := by
  rw [posterior, Partitions.partOf_eq_of_mem hs hω]

/-- Two states in the same part of the partition have the same posterior. -/
lemma posterior_eq_posterior_of_mem_partOf {ω' : Ω} (h : ω' ∈ P.partOf ω) :
    posterior P μ E ω' = posterior P μ E ω := by
  rw [posterior, posterior, Partitions.mem_partOf_iff_partOf_eq_partOf.1 h]

/-- A larger event has a larger posterior. -/
lemma posterior_mono {F : Set Ω} (hEF : E ⊆ F) : posterior P μ E ω ≤ posterior P μ F ω :=
  ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hEF)) _

/-- The posterior of an event is at most one. This holds for every measure and every part,
including null parts and parts of infinite mass, where the posterior is zero. -/
lemma posterior_le_one : posterior P μ E ω ≤ 1 :=
  ENNReal.div_le_of_le_mul (by simpa only [one_mul] using measure_mono inter_subset_right)

/-- **Normalization.** On a part of positive finite prior mass, the posterior of the whole space
is one. Both hypotheses are needed: on a null part the totalized quotient is `0 / 0 = 0`, and on
a part of infinite mass it is `∞ / ∞ = 0`, as for counting measure on `ℕ` with a single part. -/
lemma posterior_univ (hpos : μ (P.partOf ω) ≠ 0) (hfin : μ (P.partOf ω) ≠ ∞) :
    posterior P μ univ ω = 1 := by
  rw [posterior, univ_inter, ENNReal.div_self hpos hfin]

/-- The posterior is the value at `E` of Mathlib's conditional measure given the part of `ω`,
for a measurable part.

This is an identity between totalized quantities and holds for every measure and every set `E`.
It reads as a conditional probability only when `E` is measurable and the part has positive
finite prior mass (see `posterior_univ`). On a null part or a part of infinite mass both sides
are zero, and for a set `E` that is not measurable the value `μ (E ∩ s)` is an outer measure:
on a two-point space with the trivial σ-algebra, each singleton has posterior one. -/
lemma posterior_eq_cond (h : MeasurableSet (P.partOf ω)) :
    posterior P μ E ω = μ[E | P.partOf ω] := by
  rw [posterior, ProbabilityTheory.cond_apply h, div_eq_mul_inv, mul_comm, inter_comm]

/-! ### Measurability of the posterior -/

/-- The set of states at which the posterior takes a value in `T` is a union of parts. -/
lemma posterior_preimage_eq_biUnion (P : Partitions Ω) (μ : Measure Ω) (E : Set Ω)
    (T : Set ℝ≥0∞) :
    posterior P μ E ⁻¹' T = ⋃ s ∈ {s : Set Ω | s ∈ P ∧ μ (E ∩ s) / μ s ∈ T}, s := by
  ext ω
  simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
  refine ⟨fun hω ↦ ⟨P.partOf ω, ⟨P.partOf_mem ω, hω⟩, P.mem_partOf_self ω⟩, ?_⟩
  rintro ⟨s, ⟨hs, hT⟩, hωs⟩
  rwa [posterior_eq_of_mem hs hωs]

/-- For a countable measurable partition, the set of states at which the posterior of `E` takes
a value in `T` is measurable, for every set `T` of values and every set `E`. In particular the
posterior is a measurable function for every σ-algebra on `ℝ≥0∞`. -/
lemma measurableSet_preimage_posterior (hP : P.Measurable) (hc : (P : Set (Set Ω)).Countable)
    (μ : Measure Ω) (E : Set Ω) (T : Set ℝ≥0∞) : MeasurableSet (posterior P μ E ⁻¹' T) := by
  rw [posterior_preimage_eq_biUnion]
  exact .biUnion (hc.mono fun _ hs ↦ hs.1) fun s hs ↦ hP s hs.1

/-- For a countable measurable partition, the event that the posterior of `E` equals `q` is
measurable. -/
lemma measurableSet_setOf_posterior_eq (hP : P.Measurable) (hc : (P : Set (Set Ω)).Countable)
    (μ : Measure Ω) (E : Set Ω) (q : ℝ≥0∞) : MeasurableSet {ω | posterior P μ E ω = q} :=
  measurableSet_preimage_posterior hP hc μ E {q}

/-! ### Aggregation over the parts of a finer partition -/

/-- **Aggregation before division.** Let `P` be a measurable partition refining `Q`, with
countably many parts inside the part of `Q` at `ω`, and let `E` be a measurable event. If
`μ (E ∩ s) = q * μ s` on each part `s` of `P` inside `Q.partOf ω`, then
`μ (E ∩ Q.partOf ω) = q * μ (Q.partOf ω)`. No part needs positive measure and `μ` need not be
finite. -/
theorem measure_inter_partOf_eq_mul_of_le (hP : P.Measurable) (hPQ : P ≤ Q)
    (hE : MeasurableSet E) (ω : Ω) (hc : {s ∈ P | s ⊆ Q.partOf ω}.Countable) {q : ℝ≥0∞}
    (h : ∀ s ∈ P, s ⊆ Q.partOf ω → μ (E ∩ s) = q * μ s) :
    μ (E ∩ Q.partOf ω) = q * μ (Q.partOf ω) := by
  have hdisj : {s ∈ P | s ⊆ Q.partOf ω}.PairwiseDisjoint fun s ↦ s :=
    P.isPartition.pairwiseDisjoint.subset fun _ hs ↦ hs.1
  rw [Partitions.partOf_eq_biUnion_of_le hPQ ω, inter_iUnion₂,
    measure_biUnion hc hdisj fun s hs ↦ hP s hs.1, ← ENNReal.tsum_mul_left,
    measure_biUnion hc ?_ fun s hs ↦ hE.inter (hP s hs.1)]
  · exact tsum_congr fun ⟨s, hs, hsQ⟩ ↦ h s hs hsQ
  · exact hdisj.mono' fun _ _ h ↦ h.mono inter_subset_right inter_subset_right

/-- Let `P` be a measurable partition refining `Q`, with countably many parts inside the part of
`Q` at `ω`, and let that part have positive finite prior mass. If the `P`-posterior of a
measurable event `E` equals `q` at every state of `Q.partOf ω` whose `P`-part has positive mass,
then the `Q`-posterior of `E` at `ω` is `q`. Null parts of `P` need no report: they contribute
zero to both sides of the aggregation. -/
theorem posterior_eq_of_le_of_measure_partOf_ne_zero (hP : P.Measurable) (hPQ : P ≤ Q)
    (hE : MeasurableSet E) (ω : Ω) (hc : {s ∈ P | s ⊆ Q.partOf ω}.Countable)
    (hpos : μ (Q.partOf ω) ≠ 0) (hfin : μ (Q.partOf ω) ≠ ∞) {q : ℝ≥0∞}
    (h : ∀ ω' ∈ Q.partOf ω, μ (P.partOf ω') ≠ 0 → posterior P μ E ω' = q) :
    posterior Q μ E ω = q := by
  rw [posterior, eq_comm, ENNReal.eq_div_iff hpos hfin, mul_comm]
  refine (measure_inter_partOf_eq_mul_of_le hP hPQ hE ω hc fun s hs hsQ ↦ ?_).symm
  obtain ⟨ω', hω'⟩ := nonempty_of_mem_partition P.isPartition hs
  obtain hs0 | hs0 := eq_or_ne (μ s) 0
  · rw [hs0, mul_zero, measure_mono_null inter_subset_right hs0]
  · rw [← h ω' (hsQ hω') (by rwa [Partitions.partOf_eq_of_mem hs hω']),
      posterior_eq_of_mem hs hω',
      ENNReal.div_mul_cancel hs0 (ne_top_of_le_ne_top hfin (measure_mono hsQ))]

/-- Let `P` be a measurable partition into parts of positive measure, `Q` a coarser partition and
`E` a measurable event. If the `P`-posterior of `E` equals `q` at every state of `Q.partOf ω`, then
the `Q`-posterior of `E` at `ω` is `q`. -/
theorem posterior_eq_of_le [IsFiniteMeasure μ] (hP : P.Measurable) (hpos : ∀ s ∈ P, 0 < μ s)
    (hPQ : P ≤ Q) (hE : MeasurableSet E) (ω : Ω) {q : ℝ≥0∞}
    (h : ∀ ω' ∈ Q.partOf ω, posterior P μ E ω' = q) :
    posterior Q μ E ω = q :=
  posterior_eq_of_le_of_measure_partOf_ne_zero hP hPQ hE ω
    ((Partitions.countable_of_measure_pos hP hpos).mono fun _ hs ↦ hs.1)
    (pos_mono (Partitions.partOf_mono hPQ ω) (hpos _ (P.partOf_mem ω))).ne'
    (measure_ne_top _ _) fun ω' hω' _ ↦ h ω' hω'

end MathEconLib.Epistemic
