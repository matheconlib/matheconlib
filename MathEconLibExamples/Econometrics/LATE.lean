/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import MathEconLibExamples.Econometrics.BoundedExclusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The local average treatment effect

Each unit has a potential treatment `D(z)` for each value `z` of a binary instrument and a
potential outcome `Y(d)` for each treatment status `d`. The observed treatment is `D(Z)` and the
observed outcome is `Y(D(Z))`. These two operations use the shared `PotentialResponse` interface.
Writing potential outcomes as functions of treatment alone builds in the exclusion restriction:
the instrument affects outcomes only through treatment.

Units fall into four types by their potential treatments: compliers (`D(0) = 0`, `D(1) = 1`),
always-takers, never-takers, and defiers (`D(0) = 1`, `D(1) = 0`). The theorem of Imbens and
Angrist (1994) states that if the instrument is independent of the potential treatments and
outcomes, and there are no defiers, then the first stage is the share of compliers. If that share
is positive, the Wald ratio is the average treatment effect among compliers, the local average
treatment effect.

The development reuses `BinaryInstrumentData` from the bounded-exclusion example, together with
its `groupMean`, `contrast`, `firstStage`, `reducedForm`, and `waldRatio`, and nothing else from
that file. The observed data of a potential-outcomes model are a binary-instrument law whose
regressor is the treatment indicator, so `waldRatio` is the same estimand in both developments.
Group-mean congruence uses `FinDist.expect_conditionalOn_congr`. The other finite-law helpers are
private to this file and follow from `FinDist.expect_mixture` and `FinDist.expect_eq_sum_support`.

## Main definitions

* `BinaryIVPotentialOutcomes`: A finite law with a binary instrument, potential treatments, and
  potential outcomes.
* `BinaryIVPotentialOutcomes.toBinaryInstrumentData`: The observed instrument, treatment
  indicator, and outcome.
* `BinaryIVPotentialOutcomes.InstrumentIndependent`: Every function of the potential treatments
  and outcomes has the same conditional mean in both instrument groups.
* `BinaryIVPotentialOutcomes.NoDefiers`: Monotonicity, `D(0) ≤ D(1)` at every state of positive
  probability.
* `BinaryIVPotentialOutcomes.late`: The average treatment effect `E[Y(1) - Y(0) ∣ complier]`.

## Main statements

* `BinaryIVPotentialOutcomes.firstStage_eq_probEvent_compliers`: Under independence and
  monotonicity, the first stage is the probability of a complier.
* `BinaryIVPotentialOutcomes.waldRatio_eq_late`: **Imbens–Angrist.** The Wald ratio is the
  local average treatment effect.
* `BinaryIVPotentialOutcomes.instrumentIndependent_iff_probEvent_eq`: The mean-based
  independence assumption is equality of the conditional distributions of the potential-outcome
  profile in the two instrument groups.
* `BinaryIVPotentialOutcomes.firstStage_ne_zero_iff`: Under independence and monotonicity, the
  first stage is nonzero exactly when compliers have positive probability.
* `BinaryIVPotentialOutcomes.waldRatio_eq_of_constant_effect`: With a common complier effect `β`,
  the Wald ratio is `β`. This identifies the complier effect only, not a linear structural
  model for all units.
* `BinaryIVPotentialOutcomes.randomized_instrumentIndependent`: A uniformly randomized instrument
  satisfies the independence assumption.

The checked applications in `LATEExamples` show a population in which the Wald ratio recovers the
complier effect `2` while the average treatment effect is `1`, and a population with defiers in
which every unit has a positive treatment effect but the Wald ratio is `-1`. A third population
has no compliers: its first stage is zero, so relevance fails and `late` is undefined.

## References

Guido W. Imbens and Joshua D. Angrist (1994), *Identification and Estimation of Local Average
Treatment Effects*, *Econometrica* **62**(2), 467–475.
[DOI: 10.2307/2951620](https://doi.org/10.2307/2951620).
Theorem 1 (p. 470), under Condition 1 (existence of instruments, p. 468) and Condition 2
(monotonicity, p. 469). The source allows a general instrument and identifies the effect for any
two support points `z`, `w` with `P(z) ≠ P(w)`. This development specializes to a binary
instrument (`z = 1`, `w = 0`) and to a finite law. Condition 1 states independence from
`(Y(0), Y(1), D(z))` for each `z`; here we assume independence from the full profile
`(D(0), D(1), Y(0), Y(1))` via instrument-group means.
`instrumentIndependent_iff_probEvent_eq` characterizes this full-profile assumption by equality
of conditional profile distributions. The source's
monotonicity allows either direction for all units; here the direction is `D(0) ≤ D(1)` and it is
required only at states of positive probability. The source's nonzero first stage, `P(1) ≠ P(0)`,
is replaced by positive complier probability, equivalent under these assumptions by
`firstStage_ne_zero_iff`.

Joshua D. Angrist, Guido W. Imbens, and Donald B. Rubin (1996), *Identification of Causal Effects
Using Instrumental Variables*, *Journal of the American Statistical Association* **91**(434),
444–455. [DOI: 10.1080/01621459.1996.10476902](https://doi.org/10.1080/01621459.1996.10476902).
The complier, always-taker, never-taker, and defier classification.
-/

@[expose] public section

open MathEconLib.CausalInference (PotentialResponse)
open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics

/-! ### Finite-law helpers

These are general statements about `FinDist`, kept private here. The total-expectation identity
is obtained from the existing `FinDist.expect_mixture`, by writing a law as the mixture of its two
conditional laws on complementary events of positive probability, and support congruence
from `FinDist.expect_eq_sum_support`. -/

section FinDistHelpers

variable {α : Type*} [Fintype α]

/-- An expectation depends only on the values of the function at outcomes of positive
probability. -/
private theorem expect_congr_of_pmf_pos (d : FinDist α) {f g : α → ℝ}
    (h : ∀ x, 0 < d.pmf x → f x = g x) : d.expect f = d.expect g := by
  rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x (Finset.mem_filter.mp hx).2]

/-- An event and its complement have total probability one. -/
private theorem probEvent_add_probEvent (d : FinDist α) (e e' : Set α) [DecidablePred (· ∈ e)]
    [DecidablePred (· ∈ e')] (he' : ∀ x, x ∈ e' ↔ x ∉ e) :
    d.probEvent e + d.probEvent e' = 1 := by
  rw [FinDist.probEvent_eq_sum_ite, FinDist.probEvent_eq_sum_ite, ← Finset.sum_add_distrib,
    ← d.sum_one]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ e <;> simp [hx, he']

/-- A law is the mixture of its conditional laws given an event and its complement, weighted by
their probabilities. -/
private theorem eq_mixture_conditionalOn (d : FinDist α) (e e' : Set α) [DecidablePred (· ∈ e)]
    [DecidablePred (· ∈ e')] (he' : ∀ x, x ∈ e' ↔ x ∉ e) (hpos : 0 < d.probEvent e)
    (hpos' : 0 < d.probEvent e') :
    d = FinDist.mixture ⟨d.probEvent e, d.probEvent_nonneg e,
      by linarith [probEvent_add_probEvent d e e' he']⟩
      (d.conditionalOn e hpos) (d.conditionalOn e' hpos') := by
  have hsum := probEvent_add_probEvent d e e' he'
  refine FinDist.ext _ _ fun x ↦ ?_
  rw [FinDist.mixture_pmf]
  simp only [FinDist.pmf_eq_coe, FinDist.conditionalOn_apply]
  by_cases hx : x ∈ e
  · rw [FinDist.condProb_eq_of_pos _ _ hx hpos,
      FinDist.condProb_eq_zero_of_notMem _ _ fun h ↦ (he' x).mp h hx]
    field_simp
    ring
  · rw [FinDist.condProb_eq_zero_of_notMem _ _ hx,
      FinDist.condProb_eq_of_pos _ _ ((he' x).mpr hx) hpos',
      show 1 - d.probEvent e = d.probEvent e' by linarith]
    field_simp
    ring

/-- **Total expectation.** An expectation is the probability-weighted average of the conditional
expectations given an event and given its complement. -/
private theorem expect_eq_probEvent_mul_add (d : FinDist α) (e e' : Set α)
    [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')] (he' : ∀ x, x ∈ e' ↔ x ∉ e)
    (hpos : 0 < d.probEvent e) (hpos' : 0 < d.probEvent e') (f : α → ℝ) :
    d.expect f = d.probEvent e * (d.conditionalOn e hpos).expect f +
      d.probEvent e' * (d.conditionalOn e' hpos').expect f := by
  conv_lhs => rw [eq_mixture_conditionalOn d e e' he' hpos hpos']
  rw [FinDist.expect_mixture]
  change d.probEvent e • _ + (1 - d.probEvent e) • _ = _
  rw [smul_eq_mul, smul_eq_mul]
  linear_combination -(d.conditionalOn e' hpos').expect f * probEvent_add_probEvent d e e' he'

/-- The expectation of a function truncated to a positive-probability event is the probability of
the event times the conditional expectation given it. -/
private theorem expect_ite_eq_probEvent_mul (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < d.probEvent e) (f : α → ℝ) :
    d.expect (fun x ↦ if x ∈ e then f x else 0) =
      d.probEvent e * (d.conditionalOn e hpos).expect f := by
  rw [FinDist.expect_conditionalOn, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul,
    FinDist.expect_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- An event probability is the expectation of the event indicator. -/
private theorem probEvent_eq_expect_ite (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] :
    d.probEvent e = d.expect (fun x ↦ if x ∈ e then 1 else 0) := by
  rw [FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- The expectation of a function of a variable `π` is the sum over the values of `π` of the
function's value times the probability of that value. -/
private theorem expect_comp_eq_sum_image {β : Type*} [DecidableEq β] (d : FinDist α) (π : α → β)
    (g : β → ℝ) :
    d.expect (fun x ↦ g (π x)) = ∑ v ∈ Finset.univ.image π, g v * d.probEvent {x | π x = v} := by
  rw [FinDist.expect_eq_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π)
    (g := π) fun x _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ x)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [FinDist.probEvent_eq_sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2, smul_eq_mul, mul_comm]
  rfl

end FinDistHelpers

/-! ### Total expectation across instrument groups -/

namespace BinaryInstrumentData

variable {Ω : Type*} [Fintype Ω] (D : BinaryInstrumentData Ω)

/-- The two instrument groups are complementary. -/
private theorem mem_false_iff (ω : Ω) :
    ω ∈ {ω | D.instrument ω = false} ↔ ω ∉ {ω | D.instrument ω = true} := by
  simp

/-- A variable with the same mean in both instrument groups has that mean unconditionally. -/
private theorem groupMean_eq_expect_of_groupMean_eq {X : Ω → ℝ}
    (h : D.groupMean true X = D.groupMean false X) (z : Bool) :
    D.groupMean z X = D.law.expect X := by
  have htotal := expect_eq_probEvent_mul_add D.law _ _ D.mem_false_iff (D.probEvent_pos true)
    (D.probEvent_pos false) X
  have hsum := probEvent_add_probEvent D.law _ _ D.mem_false_iff
  change D.law.expect X = _ * D.groupMean true X + _ * D.groupMean false X at htotal
  rw [← h] at htotal
  cases z
  · rw [← h]
    linear_combination -htotal - D.groupMean true X * hsum
  · linear_combination -htotal - D.groupMean true X * hsum

end BinaryInstrumentData

/-! ### Potential treatments and outcomes -/

/-- A finite law over units with a binary instrument, a potential treatment `D(z)` for each
instrument value, and a potential outcome `Y(d)` for each treatment status. Potential outcomes
do not depend on the instrument, which is the exclusion restriction. Both instrument values occur
with positive probability. -/
structure BinaryIVPotentialOutcomes (Ω : Type*) [Fintype Ω] where
  /-- The law of units. -/
  law : FinDist Ω
  /-- The binary instrument assigned to each unit. -/
  instrument : Ω → Bool
  /-- The potential treatment `D(z)` under each instrument value. -/
  potentialTreatment : Bool → Ω → Bool
  /-- The potential outcome `Y(d)` under each treatment status. -/
  potentialOutcome : Bool → Ω → ℝ
  /-- Each instrument value occurs with positive probability. -/
  probEvent_pos : ∀ z, 0 < law.probEvent {ω | instrument ω = z}

namespace BinaryIVPotentialOutcomes

variable {Ω : Type*} [Fintype Ω] (M : BinaryIVPotentialOutcomes Ω)

/-- The indicator `1` for `true` and `0` for `false`. -/
def boolIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

/-- The observed treatment `D(Z)`. -/
def observedTreatment (ω : Ω) : Bool :=
  PotentialResponse.select M.potentialTreatment M.instrument ω

/-- The observed outcome `Y(D(Z))`. -/
def observedOutcome (ω : Ω) : ℝ :=
  PotentialResponse.select M.potentialOutcome M.observedTreatment ω

/-- Selecting the outcome at the observed treatment agrees with selecting the composed response
at the realized instrument. -/
theorem observedOutcome_eq_select_comp :
    M.observedOutcome =
      PotentialResponse.select (PotentialResponse.comp M.potentialOutcome M.potentialTreatment)
        M.instrument :=
  (PotentialResponse.select_comp M.potentialOutcome M.potentialTreatment M.instrument).symm

/-- The observed data: the instrument, the treatment indicator as regressor, and the outcome. -/
noncomputable def toBinaryInstrumentData : BinaryInstrumentData Ω where
  law := M.law
  instrument := M.instrument
  regressor ω := boolIndicator (M.observedTreatment ω)
  outcome := M.observedOutcome
  probEvent_pos := M.probEvent_pos

/-- A unit's potential-outcome profile: its potential treatments and its potential outcomes. -/
def profile (ω : Ω) : (Bool → Bool) × (Bool → ℝ) :=
  (fun z ↦ M.potentialTreatment z ω, fun d ↦ M.potentialOutcome d ω)

/-- The instrument is independent of the potential treatments and outcomes: every real function
of a unit's potential treatments and potential outcomes has the same conditional mean in both
instrument groups. By `instrumentIndependent_iff_probEvent_eq`, this is equivalent to equality of
the conditional distributions of the potential-outcome profile in the two instrument groups. -/
def InstrumentIndependent : Prop :=
  ∀ g : (Bool → Bool) → (Bool → ℝ) → ℝ,
    M.toBinaryInstrumentData.groupMean true
        (fun ω ↦ g (M.potentialTreatment · ω) (M.potentialOutcome · ω)) =
      M.toBinaryInstrumentData.groupMean false
        (fun ω ↦ g (M.potentialTreatment · ω) (M.potentialOutcome · ω))

open scoped Classical in
/-- **Independence as equal conditional distributions.** The mean-based independence assumption
holds exactly when every set of potential-outcome profiles has the same conditional probability
in both instrument groups. Since both groups have positive probability, this is the statement that
the instrument and the profile are independent. -/
theorem instrumentIndependent_iff_probEvent_eq :
    M.InstrumentIndependent ↔
      ∀ A : Set ((Bool → Bool) × (Bool → ℝ)),
        (M.law.conditionalOn {ω | M.instrument ω = true} (M.probEvent_pos true)).probEvent
            {ω | M.profile ω ∈ A} =
          (M.law.conditionalOn {ω | M.instrument ω = false} (M.probEvent_pos false)).probEvent
            {ω | M.profile ω ∈ A} := by
  constructor
  · intro h A
    rw [probEvent_eq_expect_ite, probEvent_eq_expect_ite]
    exact h fun t y ↦ if (t, y) ∈ A then 1 else 0
  · intro h g
    have key := fun c : FinDist Ω ↦
      expect_comp_eq_sum_image c M.profile (fun p ↦ g p.1 p.2)
    refine (key (M.law.conditionalOn {ω | M.instrument ω = true} (M.probEvent_pos true))).trans
      (Eq.trans ?_
        (key (M.law.conditionalOn {ω | M.instrument ω = false} (M.probEvent_pos false))).symm)
    refine Finset.sum_congr rfl fun v _ ↦ congrArg _ ?_
    convert h {v} using 2 <;> simp

/-- Monotonicity: no unit of positive probability is a defier, taking treatment when the
instrument is off but not when it is on. -/
def NoDefiers : Prop :=
  ∀ ω, 0 < M.law ω → M.potentialTreatment false ω = true → M.potentialTreatment true ω = true

/-- The compliers, who take treatment exactly when the instrument is on. -/
def compliers : Set Ω :=
  {ω | M.potentialTreatment true ω = true ∧ M.potentialTreatment false ω = false}

instance : DecidablePred (· ∈ M.compliers) := fun ω ↦
  inferInstanceAs
    (Decidable (M.potentialTreatment true ω = true ∧ M.potentialTreatment false ω = false))

/-- The local average treatment effect `E[Y(1) - Y(0) ∣ complier]`, defined when compliers have
positive probability. -/
noncomputable def late (hC : 0 < M.law.probEvent M.compliers) : ℝ :=
  (M.law.conditionalOn M.compliers hC).expect
    (fun ω ↦ M.potentialOutcome true ω - M.potentialOutcome false ω)

/-- On instrument group `z`, a group mean of an observed variable is the group mean of its
potential counterpart at `z`. -/
private theorem groupMean_congr (z : Bool) {X Y : Ω → ℝ}
    (h : ∀ ω, M.instrument ω = z → X ω = Y ω) :
    M.toBinaryInstrumentData.groupMean z X = M.toBinaryInstrumentData.groupMean z Y :=
  FinDist.expect_conditionalOn_congr _ _ _ fun ω hω ↦ h ω hω

/-- Under independence, the group mean of a function of potential treatments and outcomes is its
unconditional mean. -/
private theorem groupMean_eq_expect (hind : M.InstrumentIndependent) (z : Bool)
    (g : (Bool → Bool) → (Bool → ℝ) → ℝ) :
    M.toBinaryInstrumentData.groupMean z
        (fun ω ↦ g (M.potentialTreatment · ω) (M.potentialOutcome · ω)) =
      M.law.expect (fun ω ↦ g (M.potentialTreatment · ω) (M.potentialOutcome · ω)) :=
  M.toBinaryInstrumentData.groupMean_eq_expect_of_groupMean_eq (hind g) z

/-- Under independence, an instrument contrast of observed variables is the expected difference of
their potential counterparts at `z = 1` and `z = 0`. -/
private theorem contrast_eq_expect_sub (hind : M.InstrumentIndependent)
    (X : Ω → ℝ) (g : Bool → (Bool → Bool) → (Bool → ℝ) → ℝ)
    (hX : ∀ ω, X ω = g (M.instrument ω) (M.potentialTreatment · ω) (M.potentialOutcome · ω)) :
    M.toBinaryInstrumentData.contrast X =
      M.law.expect (fun ω ↦ g true (M.potentialTreatment · ω) (M.potentialOutcome · ω) -
        g false (M.potentialTreatment · ω) (M.potentialOutcome · ω)) := by
  rw [BinaryInstrumentData.contrast,
    M.groupMean_congr true (Y := fun ω ↦ g true (M.potentialTreatment · ω) (M.potentialOutcome · ω))
      fun ω hω ↦ by rw [hX, hω],
    M.groupMean_congr false (Y := fun ω ↦ g false (M.potentialTreatment · ω)
      (M.potentialOutcome · ω)) fun ω hω ↦ by rw [hX, hω],
    M.groupMean_eq_expect hind, M.groupMean_eq_expect hind]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub]

/-- Without defiers, the treatment response `D(1) - D(0)` is the complier indicator at every state
of positive probability. -/
private theorem treatmentResponse_eq_ite (hmono : M.NoDefiers) {ω : Ω} (hω : 0 < M.law ω) :
    boolIndicator (M.potentialTreatment true ω) - boolIndicator (M.potentialTreatment false ω) =
      if ω ∈ M.compliers then 1 else 0 := by
  have h := hmono ω hω
  split_ifs with hc
  · obtain ⟨h₁, h₀⟩ := hc
    simp [boolIndicator, h₁, h₀]
  · simp only [compliers, Set.mem_ofPred_eq, not_and] at hc
    cases h₁ : M.potentialTreatment true ω <;> cases h₀ : M.potentialTreatment false ω <;>
      simp_all [boolIndicator]

/-- Without defiers, the outcome response `Y(D(1)) - Y(D(0))` is the treatment effect for
compliers and zero for everyone else, at every state of positive probability. -/
private theorem outcomeResponse_eq_ite (hmono : M.NoDefiers) {ω : Ω} (hω : 0 < M.law ω) :
    M.potentialOutcome (M.potentialTreatment true ω) ω -
        M.potentialOutcome (M.potentialTreatment false ω) ω =
      if ω ∈ M.compliers then M.potentialOutcome true ω - M.potentialOutcome false ω else 0 := by
  have h := hmono ω hω
  split_ifs with hc
  · obtain ⟨h₁, h₀⟩ := hc
    simp [h₁, h₀]
  · simp only [compliers, Set.mem_ofPred_eq, not_and] at hc
    cases h₁ : M.potentialTreatment true ω <;> cases h₀ : M.potentialTreatment false ω <;>
      simp_all

/-- **The first stage counts compliers.** Under independence and monotonicity, the first stage is
the probability that a unit is a complier. -/
theorem firstStage_eq_probEvent_compliers (hind : M.InstrumentIndependent)
    (hmono : M.NoDefiers) :
    M.toBinaryInstrumentData.firstStage = M.law.probEvent M.compliers := by
  rw [BinaryInstrumentData.firstStage, M.contrast_eq_expect_sub hind
    M.toBinaryInstrumentData.regressor (fun z d _ ↦ boolIndicator (d z)) fun ω ↦ rfl]
  beta_reduce
  rw [expect_congr_of_pmf_pos M.law fun ω hω ↦ M.treatmentResponse_eq_ite hmono hω,
    FinDist.probEvent_eq_sum_ite, FinDist.expect_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> simp

/-- **Imbens–Angrist (1994), Theorem 1.** If the instrument is independent of the potential
treatments and outcomes, no unit is a defier, and compliers have positive probability, then the
Wald ratio equals the local average treatment effect. -/
theorem waldRatio_eq_late (hind : M.InstrumentIndependent) (hmono : M.NoDefiers)
    (hC : 0 < M.law.probEvent M.compliers) :
    M.toBinaryInstrumentData.waldRatio = M.late hC := by
  have hreduced :
      M.toBinaryInstrumentData.reducedForm = M.law.probEvent M.compliers * M.late hC := by
    rw [BinaryInstrumentData.reducedForm, M.contrast_eq_expect_sub hind
      M.toBinaryInstrumentData.outcome (fun z d y ↦ y (d z)) fun ω ↦ rfl]
    beta_reduce
    rw [expect_congr_of_pmf_pos M.law fun ω hω ↦ M.outcomeResponse_eq_ite hmono hω, late,
      expect_ite_eq_probEvent_mul]
  rw [BinaryInstrumentData.waldRatio, hreduced, M.firstStage_eq_probEvent_compliers hind hmono,
    mul_div_cancel_left₀ _ hC.ne']

/-- **Relevance is the existence of compliers.** Under independence and monotonicity, the first
stage is nonzero exactly when compliers have positive probability. Without compliers there is no
relevant first stage and `late` is undefined. -/
theorem firstStage_ne_zero_iff (hind : M.InstrumentIndependent) (hmono : M.NoDefiers) :
    M.toBinaryInstrumentData.firstStage ≠ 0 ↔ 0 < M.law.probEvent M.compliers := by
  rw [M.firstStage_eq_probEvent_compliers hind hmono]
  exact ⟨fun h ↦ lt_of_le_of_ne (M.law.probEvent_nonneg _) (Ne.symm h), fun h ↦ h.ne'⟩

/-- **Constant complier effects.** If every complier has the same treatment effect `β`, the Wald
ratio is `β`. Only the effect among compliers is pinned down: the hypothesis says nothing about
always-takers or never-takers, so it does not recover the whole linear structural model of the
bounded-exclusion example. -/
theorem waldRatio_eq_of_constant_effect (hind : M.InstrumentIndependent) (hmono : M.NoDefiers)
    (hC : 0 < M.law.probEvent M.compliers) {β : ℝ}
    (hβ : ∀ ω ∈ M.compliers, M.potentialOutcome true ω - M.potentialOutcome false ω = β) :
    M.toBinaryInstrumentData.waldRatio = β := by
  rw [M.waldRatio_eq_late hind hmono hC, late]
  exact FinDist.expect_conditionalOn_of_forall_mem _ _ _ hβ

/-! ### Randomized instruments -/

section Randomized

variable (T : Type*) [Fintype T] [Nonempty T]

/-- A randomized experiment over unit types `T`: the instrument is drawn uniformly and
independently of the type, and potential treatments and outcomes depend only on the type. The
state space is `Bool × T` with the uniform law. -/
noncomputable def randomized (treat : Bool → T → Bool) (out : Bool → T → ℝ) :
    BinaryIVPotentialOutcomes (Bool × T) where
  law := FinDist.uniform
  instrument := Prod.fst
  potentialTreatment z ω := treat z ω.2
  potentialOutcome d ω := out d ω.2
  probEvent_pos z := by
    rw [FinDist.probEvent_uniform]
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨(z, Classical.arbitrary T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩))
      (Nat.cast_pos.mpr Fintype.card_pos)

variable {T}

/-- In a randomized experiment, an instrument-group mean is the average over unit types at that
instrument value. -/
private theorem randomized_groupMean (treat : Bool → T → Bool) (out : Bool → T → ℝ) (z : Bool)
    (X : Bool × T → ℝ) :
    (randomized T treat out).toBinaryInstrumentData.groupMean z X =
      (Fintype.card T : ℝ)⁻¹ * ∑ t, X (z, t) := by
  have h := FinDist.expect_conditionalOn_uniform (α := Bool × T) {ω | ω.1 = z}
    ((randomized T treat out).probEvent_pos z) X
  have key (Y : Bool × T → ℝ) :
      ∑ ω ∈ Finset.univ.filter (fun ω : Bool × T ↦ ω.1 = z), Y ω = ∑ t, Y (z, t) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    cases z <;> simp
  have hcard : ∑ ω ∈ Finset.univ.filter (fun ω : Bool × T ↦ ω.1 = z), (1 : ℝ) =
      Fintype.card T := by
    rw [key]
    simp
  refine h.trans ?_
  rw [smul_eq_mul, Finset.cast_card, ← hcard, ← key X]
  congr

/-- **Randomization delivers independence.** A uniformly randomized instrument is independent of
the potential treatments and outcomes. -/
theorem randomized_instrumentIndependent (treat : Bool → T → Bool) (out : Bool → T → ℝ) :
    (randomized T treat out).InstrumentIndependent := fun g ↦ by
  rw [randomized_groupMean, randomized_groupMean]
  rfl

end Randomized

end BinaryIVPotentialOutcomes

/-! ### Checked applications -/

namespace LATEExamples

open BinaryIVPotentialOutcomes

/-- Potential treatments for three unit types: a complier, an always-taker, and a never-taker. -/
def typeTreatment (z : Bool) : Fin 3 → Bool :=
  ![z, true, false]

/-- Potential outcomes: the complier has effect `2`, the always-taker `4`, the never-taker `-3`. -/
def typeOutcome (d : Bool) : Fin 3 → ℝ :=
  if d then ![2, 5, 0] else ![0, 1, 3]

/-- A randomized experiment with equal shares of compliers, always-takers, and never-takers. -/
noncomputable def population : BinaryIVPotentialOutcomes (Bool × Fin 3) :=
  randomized (Fin 3) typeTreatment typeOutcome

/-- The population has no defiers. -/
theorem population_noDefiers : population.NoDefiers := by
  rintro ⟨b, t⟩ - h
  fin_cases t <;> simp_all [population, randomized, typeTreatment]

/-- The compliers are exactly the units of the first type. -/
theorem mem_population_compliers_iff (ω : Bool × Fin 3) :
    ω ∈ population.compliers ↔ ω.2 = 0 := by
  obtain ⟨b, t⟩ := ω
  fin_cases t <;> simp [compliers, population, randomized, typeTreatment]

/-- Compliers have positive probability. -/
theorem population_probEvent_compliers_pos : 0 < population.law.probEvent population.compliers := by
  rw [show population.law = FinDist.uniform from rfl, FinDist.probEvent_uniform]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(true, 0),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_population_compliers_iff _).mpr rfl⟩⟩))
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- The Wald ratio recovers the complier effect `2`. This applies `waldRatio_eq_late`. -/
theorem population_waldRatio : population.toBinaryInstrumentData.waldRatio = 2 :=
  population.waldRatio_eq_of_constant_effect (randomized_instrumentIndependent _ _)
    population_noDefiers population_probEvent_compliers_pos fun ω hω ↦ by
      obtain ⟨b, t⟩ := ω
      rw [mem_population_compliers_iff] at hω
      subst hω
      simp [population, randomized, typeOutcome]

/-- The average treatment effect over the whole population is `1`, not the Wald ratio. -/
theorem population_averageEffect :
    population.law.expect (fun ω ↦ population.potentialOutcome true ω -
      population.potentialOutcome false ω) = 1 := by
  simp only [FinDist.expect_eq_sum, population, randomized, FinDist.pmf_eq_coe,
    FinDist.uniform_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    typeOutcome, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Potential treatments with two compliers and one defier, who takes treatment exactly when the
instrument is off. -/
def defierTreatment (z : Bool) : Fin 3 → Bool :=
  ![z, z, !z]

/-- Potential outcomes: the compliers have effect `1` and the defier has effect `3`. -/
def defierOutcome (d : Bool) : Fin 3 → ℝ :=
  if d then ![1, 1, 3] else ![0, 0, 0]

/-- A randomized experiment with a defier. -/
noncomputable def defierPopulation : BinaryIVPotentialOutcomes (Bool × Fin 3) :=
  randomized (Fin 3) defierTreatment defierOutcome

/-- Every unit has a strictly positive treatment effect. -/
theorem defierPopulation_effect_pos (ω : Bool × Fin 3) :
    defierPopulation.potentialOutcome false ω < defierPopulation.potentialOutcome true ω := by
  obtain ⟨b, t⟩ := ω
  fin_cases t <;> simp [defierPopulation, randomized, defierOutcome]

/-- **Monotonicity cannot be dropped.** With a defier, the Wald ratio is `-1` although every
treatment effect is positive. -/
theorem defierPopulation_waldRatio : defierPopulation.toBinaryInstrumentData.waldRatio = -1 := by
  simp only [BinaryInstrumentData.waldRatio, BinaryInstrumentData.reducedForm,
    BinaryInstrumentData.firstStage, BinaryInstrumentData.contrast, defierPopulation,
    randomized_groupMean]
  simp only [toBinaryInstrumentData, observedTreatment, observedOutcome_eq_select_comp,
    PotentialResponse.select_apply, PotentialResponse.comp_apply, randomized,
    Fin.sum_univ_three, defierTreatment, defierOutcome]
  norm_num [boolIndicator]

/-- The defier population violates monotonicity. -/
theorem not_defierPopulation_noDefiers : ¬ defierPopulation.NoDefiers := fun h ↦ by
  have := h (true, 2) (by simp [defierPopulation, randomized])
  simp [defierPopulation, randomized, defierTreatment] at this

/-- Potential treatments with no compliers: an always-taker and a never-taker. -/
def noComplierTreatment (_z : Bool) : Fin 2 → Bool :=
  ![true, false]

/-- Potential outcomes for the population without compliers: both types have effect `1`. -/
def noComplierOutcome (d : Bool) : Fin 2 → ℝ :=
  if d then ![1, 1] else ![0, 0]

/-- A randomized experiment in which the instrument moves nobody's treatment. -/
noncomputable def noComplierPopulation : BinaryIVPotentialOutcomes (Bool × Fin 2) :=
  randomized (Fin 2) noComplierTreatment noComplierOutcome

/-- The population without compliers has no defiers either. -/
theorem noComplierPopulation_noDefiers : noComplierPopulation.NoDefiers := by
  rintro ⟨b, t⟩ - h
  fin_cases t <;> simp_all [noComplierPopulation, randomized, noComplierTreatment]

/-- No unit is a complier, so compliers have probability zero. -/
theorem noComplierPopulation_probEvent_compliers :
    noComplierPopulation.law.probEvent noComplierPopulation.compliers = 0 := by
  rw [FinDist.probEvent_eq_sum_filter]
  refine Finset.sum_eq_zero fun ω hω ↦ absurd (Finset.mem_filter.mp hω).2 ?_
  obtain ⟨b, t⟩ := ω
  fin_cases t <;> simp [compliers, noComplierPopulation, randomized, noComplierTreatment]

/-- **Zero compliers.** Applying `firstStage_eq_probEvent_compliers`, the first stage is zero, so
the instrument is irrelevant. -/
theorem noComplierPopulation_firstStage :
    noComplierPopulation.toBinaryInstrumentData.firstStage = 0 := by
  rw [noComplierPopulation.firstStage_eq_probEvent_compliers
    (randomized_instrumentIndependent _ _) noComplierPopulation_noDefiers,
    noComplierPopulation_probEvent_compliers]

/-- Without compliers, the positivity hypothesis that `late` requires fails, so the local average
treatment effect is undefined. -/
theorem not_noComplierPopulation_probEvent_compliers_pos :
    ¬ 0 < noComplierPopulation.law.probEvent noComplierPopulation.compliers := by
  rw [noComplierPopulation_probEvent_compliers]
  exact lt_irrefl 0

end LATEExamples

end MathEconLib.Examples.Econometrics
