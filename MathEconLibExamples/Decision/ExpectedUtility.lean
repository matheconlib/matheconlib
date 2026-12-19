/-
Copyright (c) 2026 Ritik Jain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ritik Jain
-/
module

public import MathEconLib.Decision.ExpectedUtility
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Expected utility: worked examples

Ranking lotteries by the probability of one prize gives a continuous and independent
preference. The expected utility theorem gives a representation, and positive affine
uniqueness forces every Bernoulli utility to rank that prize above the other.

Indifference among all lotteries exercises the restricted theorem when no sure prize is
strictly preferred. Every representing Bernoulli utility is constant.
-/

@[expose] public section

namespace MathEconLib.Decision.ExpectedUtilityExamples

open MathEconLib.Probability MathEconLib.Preferences

/-! ### Ranking lotteries by the probability of one prize -/

/-- Lotteries over two prizes, ranked by the probability of the prize `0`. -/
noncomputable def probZero : CompletePreference (FinDist (Fin 2)) :=
  CompletePreference.ofUtility fun p => p.pmf 0

theorem probZero_isMixtureIndependent : IsMixtureIndependent probZero.toPreference := by
  rw [isMixtureIndependent_iff]
  intro p q r α hα
  simp only [probZero, CompletePreference.toPreference_ofUtility, Preference.ofUtility_le_iff,
    FinDist.mixture_pmf]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem probZero_isMixtureContinuous : IsMixtureContinuous probZero.toPreference := by
  rw [isMixtureContinuous_iff]
  intro p q r hqp hrq
  simp only [probZero, CompletePreference.toPreference_ofUtility, Preference.ofUtility_lt_iff]
    at hqp hrq
  have hpr : 0 < p.pmf 0 - r.pmf 0 := by linarith
  let α : unitInterval := ⟨(q.pmf 0 - r.pmf 0) / (p.pmf 0 - r.pmf 0),
    unitInterval.div_mem (by linarith) hpr.le (by linarith)⟩
  refine ⟨α, div_pos (by linarith) hpr, (div_lt_one hpr).2 (by linarith), ?_⟩
  simp only [probZero, CompletePreference.toPreference_ofUtility,
    Preference.ofUtility_antisymmRel_iff, FinDist.mixture_pmf, α]
  field_simp
  ring

/-- The expected utility theorem applied: ranking by the probability of the prize `0` is
continuous and independent, so it has an expected utility representation. -/
theorem probZero_hasExpectedUtilityRepresentation :
    HasExpectedUtilityRepresentation probZero.toPreference :=
  hasExpectedUtilityRepresentation_iff_isMixtureContinuous_and_isMixtureIndependent.2
    ⟨probZero_isMixtureContinuous, probZero_isMixtureIndependent⟩

/-- The Bernoulli function paying `1` for the prize `0` and `0` for the prize `1` represents it. -/
theorem probZero_isRepresentedBy :
    probZero.IsRepresentedBy fun p : FinDist (Fin 2) => p.expect ![(1 : ℝ), 0] := by
  intro p q
  simp [probZero, FinDist.expect_eq_sum, Fin.sum_univ_two]

/-- Uniqueness applied: every Bernoulli function for `probZero` values the prize `0` strictly
above the prize `1`. -/
theorem lt_of_probZero_isRepresentedBy {w : Fin 2 → ℝ}
    (hw : probZero.IsRepresentedBy fun p => p.expect w) : w 1 < w 0 := by
  obtain ⟨a, ha, b, hab⟩ := exists_eq_mul_add_of_isRepresentedBy probZero_isRepresentedBy hw
  have h0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = 1 := rfl
  have h1 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 1 = 0 := rfl
  rw [hab 0, hab 1, h0, h1]
  linarith

/-! ### Indifference: a constant Bernoulli function -/

/-- Indifference between all lotteries over three prizes. -/
noncomputable def indifferent : CompletePreference (FinDist (Fin 3)) :=
  CompletePreference.ofUtility fun _ => (0 : ℝ)

/-- The restricted theorem applies although no prize is strictly better than another. -/
theorem indifferent_hasExpectedUtilityRepresentation :
    HasExpectedUtilityRepresentation indifferent.toPreference :=
  hasExpectedUtilityRepresentation_of_isMixtureContinuousOn_of_isMixtureIndependentOn
    (isMixtureContinuousOn_of_not_exists fun ⟨_, _, _, _, _, _, h, _⟩ => by
      simp [indifferent] at h)
    (fun _ _ _ _ _ _ _ => by simp [indifferent])
    (fun _ _ _ _ _ _ _ => by simp [indifferent])

theorem indifferent_isRepresentedBy :
    indifferent.IsRepresentedBy fun p : FinDist (Fin 3) => p.expect fun _ => (0 : ℝ) := by
  intro p q
  simp [indifferent, FinDist.expect_const]

/-- Uniqueness applied: every Bernoulli function for indifference is constant. -/
theorem eq_of_indifferent_isRepresentedBy {w : Fin 3 → ℝ}
    (hw : indifferent.IsRepresentedBy fun p => p.expect w) (y z : Fin 3) : w y = w z := by
  obtain ⟨a, -, b, hab⟩ := exists_eq_mul_add_of_isRepresentedBy indifferent_isRepresentedBy hw
  rw [hab y, hab z]

/-! ### Expected values and representation -/

/-- A lottery paying `3000` with probability `1/4` and `0` otherwise has expected value `750`. -/
example : (FinDist.mixture ⟨0.25, by norm_num, by norm_num⟩ (FinDist.pure (0 : Fin 2))
    (FinDist.pure 1)).expect ![(3000 : ℝ), 0] = 750 := by
  simp [FinDist.expect_mixture, FinDist.expect_pure]
  norm_num

/-- The Allais paradox, with prizes `4000`, `3000` and `0` indexed by `0`, `1` and `2`:
`U(L₁) − U(R₁)` is a quarter of `U(L₂) − U(R₂)` for every `v`. -/
example (v : Fin 3 → ℝ) :
    (FinDist.mixture ⟨0.2, by norm_num, by norm_num⟩ (FinDist.pure 0) (FinDist.pure 2)).expect v -
      (FinDist.mixture ⟨0.25, by norm_num, by norm_num⟩ (FinDist.pure 1)
        (FinDist.pure 2)).expect v =
    ((FinDist.mixture ⟨0.8, by norm_num, by norm_num⟩ (FinDist.pure 0)
        (FinDist.pure 2)).expect v - (FinDist.pure 1).expect v) / 4 := by
  simp only [FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  ring

example : IsMixtureIndependent (Preference.ofUtility fun p : FinDist (Fin 2) =>
    p.expect fun z => if z = 0 then (1 : ℝ) else 0) :=
  isMixtureIndependent_of_isRepresentedBy (Preference.isRepresentedBy_ofUtility _)

/-- `−v` is not a Bernoulli function for the preference of `v`. -/
example : ¬ (Preference.ofUtility fun p : FinDist (Fin 2) =>
    p.expect fun z => (z : ℝ)).IsRepresentedBy fun p => p.expect fun z => -1 * (z : ℝ) + 0 := by
  intro h
  have := (h (FinDist.pure 0) (FinDist.pure 1)).1 (by
    simp only [Preference.ofUtility_le_iff, FinDist.expect_pure]
    norm_num)
  simp only [FinDist.expect_pure] at this
  norm_num at this

end MathEconLib.Decision.ExpectedUtilityExamples
