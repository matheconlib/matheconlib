/-
Copyright (c) 2026 The Formal Conjectures Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Bo Cowgill
-/
import MathEconLib.Matching.Classical.Marriage.RandomPreferencesUniform
import MathEconLib.Matching.Classical.Marriage.RankPreferencesDA

/-!
# Independent and correlated two-by-two proposer DA benchmarks

For any joint law, the expected average proposer rank is one plus half the probability of a
shared first choice. Different first choices give both proposers rank `1`. With a shared first
choice, one proposer gets that partner and the other gets their second choice, for an average
of `3/2`. Under independent uniform rankings, the shared choice has probability `1/2`, giving
an expectation of `5/4`.

The kernel checks all sixteen profiles using the existing executable proposer DA. This samples
preference profiles and then runs DA; it does not select uniformly among stable matchings. The
benchmark concerns ordinal rank, with rank one best, rather than cardinal welfare.

The correlated example draws one uniform permutation and gives that ranking to all four agents.
Every individual ranking still has a uniform marginal, but the rankings are dependent and DA's
expected average proposer rank is `3/2`. Thus identical individual marginals need not give the
same expected outcome under different joint profile laws.

The independent uniform model is classical; see Boris Pittel (1989), *The Average Number of
Stable Matchings*, https://doi.org/10.1137/0402048. That reference studies stable-matching counts
and asymptotic ranks; the elementary `5/4` calculation here is proved directly, without claiming
that the paper states this exact finite value. Profile-code provenance is in `RankPreferences`.
-/

namespace MathEconLibExamples.Matching.RandomPreferences

open MathEconLib.Matching.MarriageMarket
open RankProfile MeasureTheory
open scoped BigOperators

set_option maxRecDepth 4096 in
/-- Exact finite evaluation of the existing executable DA on all sixteen two-by-two profiles.
With different proposer first choices, DA gives each their first choice (eight profiles).
With a shared first choice, one proposer receives rank one and the other rank two (eight profiles).
The kernel checks this finite calculation; no external computation supplies the proof. -/
theorem sum_totalProposerRank_two :
    (∑ p : RankProfile 2 2,
      p.totalProposerRank p.toMarriageMarket.galeShapleyComputable) = 40 := by
  decide +kernel

/-- Both proposers rank the same receiver first. -/
def SameFirstChoice (p : RankProfile 2 2) : Prop :=
  (p.manRank 0).symm 0 = (p.manRank 1).symm 0

instance (p : RankProfile 2 2) : Decidable (SameFirstChoice p) :=
  inferInstanceAs (Decidable ((p.manRank 0).symm 0 = (p.manRank 1).symm 0))

set_option maxRecDepth 4096 in
private theorem totalProposerRank_eq :
    ∀ p : RankProfile 2 2,
      p.totalProposerRank p.toMarriageMarket.galeShapleyComputable =
        if SameFirstChoice p then 3 else 2 := by
  decide +kernel

/-- Under any joint law on complete two-by-two profiles, executable proposer DA has
expected average rank one plus half the probability that both proposers rank the same
receiver first. -/
theorem expectedAverageProposerRank_eq_one_add_half (μ : PMF (RankProfile 2 2)) :
    expectedAverageProposerRank μ (fun p ↦ p.toMarriageMarket.galeShapleyComputable) =
      1 + (1 / 2 : ℝ) * (μ.toMeasure {p | SameFirstChoice p}).toReal := by
  let event : Set (RankProfile 2 2) := {p | SameFirstChoice p}
  have hpoint (p : RankProfile 2 2) :
      p.averageProposerRank p.toMarriageMarket.galeShapleyComputable =
        1 + event.indicator (fun _ ↦ (1 / 2 : ℝ)) p := by
    rw [averageProposerRank_eq_total_div, totalProposerRank_eq]
    by_cases hp : SameFirstChoice p <;> norm_num [event, Set.indicator, hp]
  simp_rw [expectedAverageProposerRank, hpoint]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, integral_indicator_const _ MeasurableSet.of_discrete]
  simp [event, measureReal_def, mul_comm]

private theorem uniform_sameFirstChoice :
    ((uniformProfile 2 2).toMeasure {p | SameFirstChoice p}).toReal = (1 : ℝ) / 2 := by
  let profiles := (Finset.univ : Finset (RankProfile 2 2)).filter SameFirstChoice
  have hevent : {p | SameFirstChoice p} = (profiles : Set (RankProfile 2 2)) := by
    ext p
    simp [profiles]
  have hcard : profiles.card = 8 := by decide +kernel
  rw [hevent, PMF.toMeasure_apply_finset]
  simp only [uniformProfile, PMF.uniformFintype_apply, card, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Under independent uniform complete strict rankings in the two-by-two marriage market,
the existing executable proposer DA has expected average one-based proposer rank `5/4`.
This is a finite ordinal-rank benchmark, not a cardinal welfare or asymptotic claim. -/
theorem expectedAverageProposerRank_two :
    expectedAverageProposerRank (uniformProfile 2 2)
      (fun p ↦ p.toMarriageMarket.galeShapleyComputable) = 5 / 4 := by
  rw [expectedAverageProposerRank_eq_one_add_half, uniform_sameFirstChoice]
  norm_num

namespace Correlated

/-- Every agent on both sides uses the same strict ranking table. -/
def sharedRanks (r : Equiv.Perm (Fin 2)) : RankProfile 2 2 := ⟨fun _ ↦ r, fun _ ↦ r⟩

/-- Two equally likely profiles, with all four rankings driven by one uniform permutation. -/
noncomputable def law : PMF (RankProfile 2 2) :=
  (PMF.uniformFintype (Equiv.Perm (Fin 2))).map sharedRanks

/-- Every individual ranking has the same uniform marginal as in the independent model. -/
theorem law_map_ranking (a : Fin 2 ⊕ Fin 2) :
    law.map (fun p ↦ equivAgentRanks 2 2 p a) =
      PMF.uniformFintype (Ranking 2 2 a) := by
  cases a <;> rw [law, PMF.map_comp] <;> exact PMF.map_id _

private theorem mass_identity (i : Fin 2) :
    law.toMeasure ((fun p ↦ p.manRank i) ⁻¹' ({1} : Set (Equiv.Perm (Fin 2)))) =
      (2 : ENNReal)⁻¹ := by
  rw [law, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  norm_num [Set.preimage, sharedRanks, PMF.toMeasure_apply_singleton,
    PMF.uniformFintype_apply, Fintype.card_perm]

private theorem joint_mass_identity :
    law.toMeasure ((fun p ↦ p.manRank 0) ⁻¹' ({1} : Set (Equiv.Perm (Fin 2))) ∩
      (fun p ↦ p.manRank 1) ⁻¹' {1}) = (2 : ENNReal)⁻¹ := by
  rw [law, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  norm_num [Set.preimage, sharedRanks, PMF.toMeasure_apply_singleton,
    PMF.uniformFintype_apply, Fintype.card_perm]

/-- Uniform individual marginals do not imply that the two proposers' rankings are independent. -/
theorem not_indepFun :
    ¬ ProbabilityTheory.IndepFun (fun p : RankProfile 2 2 ↦ p.manRank 0)
      (fun p ↦ p.manRank 1) law.toMeasure := by
  intro h
  have heq := h.measure_inter_preimage_eq_mul ({1} : Set (Equiv.Perm (Fin 2))) {1}
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [joint_mass_identity, mass_identity, mass_identity] at heq
  have hreal := congrArg ENNReal.toReal heq
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal

/-- With shared first choices, DA gives one proposer rank one and the other rank two.
The expected average is 3/2 despite the uniform marginal law of every individual ranking. -/
theorem expectedAverageProposerRank_eq_three_halves :
    expectedAverageProposerRank law (fun p ↦ p.toMarriageMarket.galeShapleyComputable) =
      (3 : ℝ) / 2 := by
  rw [expectedAverageProposerRank_eq_one_add_half]
  have h : law.toMeasure {p | SameFirstChoice p} = 1 := by
    rw [law, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hevent : sharedRanks ⁻¹' {p | SameFirstChoice p} = Set.univ := by
      ext r
      simp [SameFirstChoice, sharedRanks]
    simp [hevent]
  rw [h]
  norm_num

end Correlated

end MathEconLibExamples.Matching.RandomPreferences
