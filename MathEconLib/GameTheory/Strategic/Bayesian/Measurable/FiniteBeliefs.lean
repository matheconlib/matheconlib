/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Bayesian.Measurable.Beliefs
public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Measure
public import MathEconLib.Probability.FinDist.Simplex

/-!
# Conditional beliefs of a finite prior

A finite prior `d : FinDist (∀ i, Θ i)` on finite type spaces determines each player's conditional
beliefs about opponents' types. `condBelief d i s` conditions the prior on `i`'s type being `s`
with `FinDist.conditionalOnOrSelf` and then reads the result on opponents' profiles, as the law of
`drop i`. At a type of positive marginal probability this is the prior's conditional row. At a null
type `conditionalOnOrSelf` returns the prior itself, so the belief is the unconditional opponent
law. The choice at null types does not affect the disintegration identity, so `finDistBeliefs d`
is a `ConditionalBeliefs` version for the measure of `d`, with an explicit formula at every type.

## Main definitions

* `BayesianPrior.opponentLaw`: the law of opponents' profiles under a finite prior.
* `BayesianPrior.condBelief`: a player's conditional opponent distribution at an own type.
* `BayesianPrior.finDistBeliefs`: the conditional-belief version of a finite prior.

## Main statements

* `BayesianPrior.condBelief_apply_of_pos`, `BayesianPrior.condBelief_apply_eq_div`: the belief
  formula at positive-marginal types.
* `BayesianPrior.condBelief_of_not_pos`: at null types the belief is the opponent law.
* `BayesianPrior.marginalD_mul_condBelief`: the marginal times the conditional belief is the
  prior, at every type including null types.
* `BayesianPrior.finDistBeliefs_opponents_apply_of_pos`: the kernel formula at positive-marginal
  types.
* `BayesianPrior.integral_finDistBeliefs`: belief integrals are finite expectations.

## Implementation notes

`FinDist` has no general pushforward, so `opponentLaw` writes the law of `drop i` directly: an
opponent profile gets the mass of the profiles that insert some own type into it.

The finite-prior beliefs are adapted from the standalone Crémer–McLean formalization by Arthur
Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz (Palomar entry
PALOMAR-2026-10-02-000003 v1, source https://github.com/Arthur742Ramos/cremer-mclean-lean at
commit `e0578ad`). There the conditional distribution was a real vector that does not sum to one
at null types. Here it is a `FinDist` at every type. The source is Copyright (c) 2026 Arthur Freitas
Ramos and is distributed under the BSD 3-Clause License, whose notice is reproduced in
`licenses/cremer-mclean-lean.txt`.

## Tags

bayesian games, conditional beliefs, finite priors, disintegration
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory MathEconLib.Probability

open scoped BigOperators

namespace MathEconLib.GameTheory.BayesianPrior

variable {I : Type*} [Fintype I] [DecidableEq I] {Θ : I → Type*}
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]

omit [Fintype I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] in
/-- Inserting an own type into an opponent profile and dropping it again recovers the opponents. -/
@[simp] lemma drop_insert (i : I) (s : Θ i) (θo : OpponentProfile Θ i) :
    drop i (insert i s θo) = θo := by
  funext j
  simp [drop, insert_of_ne _ _ _ j.2]

omit [Fintype I] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] in
/-- Replacing the own coordinate of an inserted profile inserts the new own type. -/
lemma update_insert (i : I) (s r : Θ i) (θo : OpponentProfile Θ i) :
    Function.update (insert i s θo) i r = insert i r θo := by
  rw [← insert_drop_eq_update, drop_insert]

omit [∀ i, DecidableEq (Θ i)] in
/-- A sum over profiles is a double sum over own types and opponent profiles. -/
lemma sum_eq_sum_insert {M : Type*} [AddCommMonoid M] (i : I) (f : (∀ j, Θ j) → M) :
    ∑ θ, f θ = ∑ s : Θ i, ∑ θo : OpponentProfile Θ i, f (insert i s θo) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piSplitAt i Θ) _ _ fun θ ↦ (congrArg f (insert_drop i θ)).symm

/-- The marginal mass of an own type is the total prior mass of the profiles that insert it. -/
lemma marginalD_eq_sum_insert (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) :
    d.marginalD i s = ∑ θo : OpponentProfile Θ i, d (insert i s θo) := by
  rw [FinDist.marginalD, Finset.sum_filter, sum_eq_sum_insert i]
  rw [Finset.sum_eq_single s (fun a _ has ↦ by simp [has]) (by simp)]
  simp

/-- The law of opponents' profiles under a finite prior, the pushforward of `d` along `drop i`:
an opponent profile gets the mass of the profiles that insert some own type into it. -/
def opponentLaw (d : FinDist (∀ j, Θ j)) (i : I) : FinDist (OpponentProfile Θ i) :=
  ⟨fun θo ↦ ∑ s, d (insert i s θo),
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ d.nonneg _, by
      rw [Finset.sum_comm, ← sum_eq_sum_insert i (fun θ ↦ d θ)]
      exact d.sum_one⟩

omit [∀ i, DecidableEq (Θ i)] in
/-- The opponent law gives an opponent profile the prior mass summed over own types. -/
lemma opponentLaw_apply (d : FinDist (∀ j, Θ j)) (i : I) (θo : OpponentProfile Θ i) :
    opponentLaw d i θo = ∑ s, d (insert i s θo) := rfl

/-- Player `i`'s conditional distribution of opponents' profiles at own type `s`: the prior
conditioned on `i`'s type being `s` by `FinDist.conditionalOnOrSelf`, read on opponents' profiles
by `opponentLaw`. At a null type the conditioning returns the prior, so the belief is the
unconditional opponent law. The choice at null types does not affect disintegration
(`marginalD_mul_condBelief`). -/
def condBelief (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) : FinDist (OpponentProfile Θ i) :=
  opponentLaw (d.conditionalOnOrSelf {θ | θ i = s}) i

/-- At a positive-marginal type the conditional belief is the conditional prior mass. -/
lemma condBelief_apply_of_pos (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (hs : 0 < d.marginalD i s) (θo : OpponentProfile Θ i) :
    condBelief d i s θo = d.condProbD i s (insert i s θo) := by
  have hpos : 0 < d.probEvent {θ | θ i = s} := (d.probEvent_coordFiber i s).symm ▸ hs
  rw [condBelief, opponentLaw_apply, ← d.conditionalOn_eq_conditionalOnOrSelf _ hpos]
  simp_rw [d.conditionalOn_apply _ hpos]
  change ∑ r, d.condProbD i s (insert i r θo) = _
  exact Finset.sum_eq_single s (fun r _ hrs ↦ d.condProbD_of_ne i s (by simpa using hrs))
    (by simp)

/-- At a positive-marginal type the conditional belief is the prior mass over the marginal. -/
lemma condBelief_apply_eq_div (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (hs : 0 < d.marginalD i s) (θo : OpponentProfile Θ i) :
    condBelief d i s θo = d (insert i s θo) / d.marginalD i s := by
  rw [condBelief_apply_of_pos d i s hs, d.condProbD_eq_of_pos i s (insert_self _ _ _) hs]

/-- At a positive-marginal type the conditional belief vector is the prior's conditional row. -/
lemma condBelief_pmf_of_pos (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (hs : 0 < d.marginalD i s) :
    (condBelief d i s).pmf = fun θo ↦ d.condProbD i s (insert i s θo) :=
  funext (condBelief_apply_of_pos d i s hs)

/-- At a null type the conditional belief is the unconditional opponent law. -/
lemma condBelief_of_not_pos (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (hs : ¬ 0 < d.marginalD i s) : condBelief d i s = opponentLaw d i := by
  have hzero : d.probEvent {θ | θ i = s} = 0 := by
    rw [d.probEvent_coordFiber i s]
    exact le_antisymm (not_lt.mp hs) (d.marginalD_nonneg i s)
  rw [condBelief, d.conditionalOnOrSelf_eq_self_of_zero _ hzero]

/-- The marginal mass of an own type times the conditional belief is the prior mass of the
inserted profile. This holds at null types too, where both sides vanish. -/
theorem marginalD_mul_condBelief (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (θo : OpponentProfile Θ i) :
    d.marginalD i s * condBelief d i s θo = d (insert i s θo) := by
  by_cases hs : 0 < d.marginalD i s
  · rw [condBelief_apply_of_pos d i s hs, d.marginalD_mul_condProbD]
    simp
  · have hzero : d.marginalD i s = 0 := le_antisymm (not_lt.mp hs) (d.marginalD_nonneg i s)
    have hle := d.pmf_le_marginalD i (insert i s θo)
    rw [insert_self, hzero] at hle
    rw [hzero, zero_mul]
    exact (le_antisymm hle (d.nonneg _)).symm

section Measurable

variable [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]

/-- A finite distribution gives each point its mass. -/
lemma _root_.MathEconLib.Probability.FinDist.toMeasure_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (d : FinDist α) (a : α) :
    d.toMeasure {a} = ENNReal.ofReal (d a) := by
  rw [FinDist.toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

/-- The prior mass of the own-type coordinate fiber is the marginal mass. -/
lemma marginalType_toMeasure_singleton (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) :
    marginalType d.toMeasure i {s} = ENNReal.ofReal (d.marginalD i s) := by
  classical
  rw [marginalType, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton s)]
  rw [FinDist.toMeasure_apply d (measurableSet_singleton s |>.preimage (measurable_pi_apply i))]
  exact congrArg ENNReal.ofReal (by convert d.probEvent_coordFiber i s; exact Iff.rfl)

/-- Conditional beliefs of a finite prior on finite types with measurable singletons. At a type of
positive marginal probability the kernel is the measure of the prior conditioned on that type; at a
null type it is the unconditional opponent law. -/
def finDistBeliefs (d : FinDist (∀ j, Θ j)) : ConditionalBeliefs d.toMeasure where
  opponents i := Kernel.ofFunOfCountable fun s ↦ (condBelief d i s).toMeasure
  isMarkov i := ⟨fun s ↦ inferInstanceAs (IsProbabilityMeasure (condBelief d i s).toMeasure)⟩
  disintegrates i := by
    have : IsMarkovKernel (Kernel.ofFunOfCountable fun s ↦ (condBelief d i s).toMeasure) :=
      ⟨fun s ↦ inferInstanceAs (IsProbabilityMeasure (condBelief d i s).toMeasure)⟩
    apply Measure.ext_of_singleton
    rintro ⟨s, θo⟩
    rw [← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton s) (measurableSet_singleton θo),
      lintegral_singleton,
      Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_drop i))
        ((measurableSet_singleton s).prod (measurableSet_singleton θo))]
    have hpre : (fun θ : ∀ j, Θ j ↦ (θ i, drop i θ)) ⁻¹' ({s} ×ˢ {θo}) = {insert i s θo} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2, insert_drop]
      · rintro rfl
        exact ⟨insert_self _ _ _, drop_insert _ _ _⟩
    rw [hpre, marginalType_toMeasure_singleton, FinDist.toMeasure_singleton]
    change (condBelief d i s).toMeasure {θo} * _ = _
    rw [FinDist.toMeasure_singleton, ← marginalD_mul_condBelief d i s θo,
      mul_comm (d.marginalD i s)]
    exact (ENNReal.ofReal_mul ((condBelief d i s).nonneg θo)).symm

/-- The finite-prior belief at an own type is the measure of the conditional belief. -/
lemma finDistBeliefs_opponents (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i) :
    (finDistBeliefs d).opponents i s = (condBelief d i s).toMeasure := rfl

/-- At a type of positive marginal probability, each opponent profile has its conditional prior
mass. -/
theorem finDistBeliefs_opponents_apply_of_pos (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (hs : 0 < d.marginalD i s) (θo : OpponentProfile Θ i) :
    (finDistBeliefs d).opponents i s {θo} = ENNReal.ofReal (d.condProbD i s (insert i s θo)) := by
  rw [finDistBeliefs_opponents, FinDist.toMeasure_singleton, condBelief_apply_of_pos d i s hs]

/-- Integrals against finite-prior beliefs are expectations under the conditional beliefs. -/
theorem integral_finDistBeliefs (d : FinDist (∀ j, Θ j)) (i : I) (s : Θ i)
    (f : OpponentProfile Θ i → ℝ) :
    ∫ θo, f θo ∂((finDistBeliefs d).opponents i s) = (condBelief d i s).expect f := by
  rw [finDistBeliefs_opponents, FinDist.expect_eq_integral]

end Measurable

end MathEconLib.GameTheory.BayesianPrior
