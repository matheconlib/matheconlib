/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Decision.ExpectedUtility
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-sided mixture independence does not imply expected utility

The prizes are 0, 1, and 2. Rank lotteries first by their mean payoff, then by
the probability of prize 1. At mean payoff 1, waive this second comparison.

The sure prize 1 and the equal mixture of 0 and 2 are indifferent. Mixing each
of them equally with the sure prize 0 gives two lotteries of mean payoff 1/2.
The mixture containing prize 1 is now strictly preferred. Even with continuity
among sure prizes, preserving the weak comparison from a lottery to a sure
prize leaves the reverse comparison free to fail.
-/

public section

namespace MathEconLib.Decision.OneSidedIndependence

open MathEconLib.Probability MathEconLib.Preferences

private noncomputable def meanPayoff (p : FinDist (Fin 3)) : ℝ :=
  p.expect fun z ↦ (z.val : ℝ)

private noncomputable def tieBreak (p : FinDist (Fin 3)) : ℝ :=
  if meanPayoff p = 1 then 0 else p.pmf 1

/-- Rank by mean payoff with a tie break by the mass on prize 1, waived at mean payoff 1. -/
noncomputable def ranking : CompletePreference (FinDist (Fin 3)) :=
  CompletePreference.ofUtility fun p ↦ (toLex (meanPayoff p, tieBreak p) : ℝ ×ₗ ℝ)

private theorem le_iff (p q : FinDist (Fin 3)) :
    p ≼[ranking] q ↔
      meanPayoff p < meanPayoff q ∨ meanPayoff p = meanPayoff q ∧ tieBreak p ≤ tieBreak q := by
  change (toLex (meanPayoff p, tieBreak p) : ℝ ×ₗ ℝ) ≤ toLex (meanPayoff q, tieBreak q) ↔ _
  rw [Prod.Lex.toLex_le_toLex]

private theorem meanPayoff_mixture (t : unitInterval) (p r : FinDist (Fin 3)) :
    meanPayoff (FinDist.mixture t p r) = (t : ℝ) * meanPayoff p + (1 - (t : ℝ)) * meanPayoff r := by
  simp only [meanPayoff, FinDist.expect_mixture, smul_eq_mul]

private theorem meanPayoff_eq (p : FinDist (Fin 3)) : meanPayoff p = p 1 + 2 * p 2 := by
  rw [meanPayoff, FinDist.expect_eq_sum, Fin.sum_univ_three]
  norm_num [smul_eq_mul, mul_comm]

private theorem eq_pure_zero_of_meanPayoff {p : FinDist (Fin 3)} (hp : meanPayoff p = 0) :
    p = FinDist.pure 0 := by
  have hs := p.sum_one
  rw [Fin.sum_univ_three] at hs
  change p 0 + p 1 + p 2 = 1 at hs
  rw [meanPayoff_eq] at hp
  apply FinDist.eq_pure_of_pmf_eq_one
  change p 0 = 1
  have hnon0 : 0 ≤ p 0 := p.nonneg 0
  have hnon1 : 0 ≤ p 1 := p.nonneg 1
  have hnon2 : 0 ≤ p 2 := p.nonneg 2
  linarith

private theorem eq_pure_two_of_meanPayoff {p : FinDist (Fin 3)} (hp : meanPayoff p = 2) :
    p = FinDist.pure 2 := by
  have hs := p.sum_one
  rw [Fin.sum_univ_three] at hs
  change p 0 + p 1 + p 2 = 1 at hs
  rw [meanPayoff_eq] at hp
  apply FinDist.eq_pure_of_pmf_eq_one
  change p 2 = 1
  have hnon0 : 0 ≤ p 0 := p.nonneg 0
  have hnon1 : 0 ≤ p 1 := p.nonneg 1
  have hnon2 : 0 ≤ p 2 := p.nonneg 2
  linarith

private theorem meanPayoff_pure_zero :
    meanPayoff (FinDist.pure (0 : Fin 3)) = 0 := by norm_num [meanPayoff, FinDist.expect_pure]

private theorem meanPayoff_pure_one :
    meanPayoff (FinDist.pure (1 : Fin 3)) = 1 := by norm_num [meanPayoff, FinDist.expect_pure]

private theorem meanPayoff_pure_two :
    meanPayoff (FinDist.pure (2 : Fin 3)) = 2 := by norm_num [meanPayoff, FinDist.expect_pure]

private theorem le_same_mean {p q : FinDist (Fin 3)} (h : meanPayoff p = meanPayoff q)
    (hle : p.pmf 1 ≤ q.pmf 1) : p ≼[ranking] q := by
  apply (le_iff _ _).2
  refine Or.inr ⟨h, ?_⟩
  simp only [tieBreak, h]
  split
  · exact le_rfl
  · exact hle

/-- The weak comparison from an arbitrary lottery to a sure prize survives a common mixture. -/
theorem isMixtureIndependentOn_degenerate_univ :
    IsMixtureIndependentOn degenerate Set.univ ranking.toPreference := by
  intro p hp q _ r t ht
  obtain ⟨z, rfl⟩ := mem_degenerate.mp hp
  -- Mixing scales a difference in mean payoffs by the same positive weight.
  rcases lt_trichotomy (meanPayoff q) (meanPayoff (FinDist.pure z)) with hlt | heq | hgt
  · have hm : meanPayoff (FinDist.mixture t q r) <
        meanPayoff (FinDist.mixture t (FinDist.pure z) r) := by
      simpa only [meanPayoff_mixture, add_comm] using
        add_lt_add_right (mul_lt_mul_of_pos_left hlt ht) ((1 - (t : ℝ)) * meanPayoff r)
    exact iff_of_true ((le_iff _ _).2 (Or.inl hlt)) ((le_iff _ _).2 (Or.inl hm))
  · -- At either extreme, a lottery of the same mean must be the same point mass.
    -- At the middle prize, its probability of prize 1 is bounded by one.
    have hp : q.pmf 1 ≤ (FinDist.pure z).pmf 1 := by
      fin_cases z
      · rw [eq_pure_zero_of_meanPayoff (heq.trans meanPayoff_pure_zero)]
        exact le_rfl
      · change q.pmf 1 ≤ (FinDist.pure (1 : Fin 3)).pmf 1
        rw [FinDist.pure_pmf_self]
        exact q.pmf_le_one 1
      · rw [eq_pure_two_of_meanPayoff (heq.trans meanPayoff_pure_two)]
        exact le_rfl
    have hp' : (FinDist.mixture t q r).pmf 1 ≤ (FinDist.mixture t (FinDist.pure z) r).pmf 1 := by
      simpa only [FinDist.mixture_pmf, add_comm] using add_le_add_right
        (mul_le_mul_of_nonneg_left hp t.2.1) ((1 - (t : ℝ)) * r.pmf 1)
    exact iff_of_true (le_same_mean heq hp)
      (le_same_mean (by simp only [meanPayoff_mixture, heq]) hp')
  · have hm : meanPayoff (FinDist.mixture t (FinDist.pure z) r) <
        meanPayoff (FinDist.mixture t q r) := by
      simpa only [meanPayoff_mixture, add_comm] using
        add_lt_add_right (mul_lt_mul_of_pos_left hgt ht) ((1 - (t : ℝ)) * meanPayoff r)
    have not_le_of_meanPayoff_lt {p q : FinDist (Fin 3)} (h : meanPayoff q < meanPayoff p) :
        ¬ (p ≼[ranking] q) := by
      intro hp
      rcases (le_iff _ _).1 hp with hlt | ⟨heq, _⟩
      · exact lt_asymm h hlt
      · exact (ne_of_gt h) heq
    exact iff_of_false (not_le_of_meanPayoff_lt hgt) (not_le_of_meanPayoff_lt hm)

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def balancedExtremes : FinDist (Fin 3) :=
  FinDist.mixture half (FinDist.pure 2) (FinDist.pure 0)

private theorem meanPayoff_balancedExtremes : meanPayoff balancedExtremes = 1 := by
  norm_num [balancedExtremes, meanPayoff_mixture, half, meanPayoff_pure_two, meanPayoff_pure_zero]

private theorem middle_indifferent : FinDist.pure (1 : Fin 3) ~[ranking] balancedExtremes := by
  have heq := meanPayoff_pure_one.trans meanPayoff_balancedExtremes.symm
  constructor
  · exact (le_iff _ _).2 (.inr ⟨heq, by
      simp [tieBreak, meanPayoff_pure_one, meanPayoff_balancedExtremes]⟩)
  · exact (le_iff _ _).2 (.inr ⟨heq.symm, by
      simp [tieBreak, meanPayoff_pure_one, meanPayoff_balancedExtremes]⟩)

/-- The middle sure prize is indifferent to the equal mixture of the two extremes. -/
theorem isMixtureContinuousOn_degenerate :
    IsMixtureContinuousOn degenerate ranking.toPreference := by
  intro p hp q hq r hr hqp hrq
  obtain ⟨a, rfl⟩ := mem_degenerate.mp hp
  obtain ⟨b, rfl⟩ := mem_degenerate.mp hq
  obtain ⟨c, rfl⟩ := mem_degenerate.mp hr
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals
    norm_num [Preference.lt, le_iff, meanPayoff_pure_zero, meanPayoff_pure_one,
      meanPayoff_pure_two] at hqp
  all_goals
    norm_num [Preference.lt, le_iff, meanPayoff_pure_zero, meanPayoff_pure_one,
      meanPayoff_pure_two] at hrq
  exact ⟨half, by norm_num [half], by norm_num [half], middle_indifferent⟩

/-- Mixing the middle prize and its binary equivalent with the worst prize breaks their tie. -/
theorem not_isMixtureIndependentOn_binary_degenerate :
    ¬ IsMixtureIndependentOn binary degenerate ranking.toPreference := by
  intro h
  have hb : balancedExtremes ∈ (binary : Set (FinDist (Fin 3))) := mixture_mem_binary _ _ _
  have hm := (h.le_iff hb (pure_mem_degenerate 1) (FinDist.pure 0) (α := half)
    (by norm_num [half])).1 middle_indifferent.1
  have hm1 : meanPayoff (FinDist.mixture half (FinDist.pure 1) (FinDist.pure 0)) = 1 / 2 := by
    norm_num [meanPayoff_mixture, meanPayoff_pure_one, meanPayoff_pure_zero, half]
  have hm2 : meanPayoff (FinDist.mixture half balancedExtremes (FinDist.pure 0)) = 1 / 2 := by
    rw [meanPayoff_mixture, meanPayoff_balancedExtremes, meanPayoff_pure_zero]
    norm_num [half]
  have hp1 : (FinDist.mixture half (FinDist.pure (1 : Fin 3)) (FinDist.pure 0)).pmf 1 = 1 / 2 := by
    simp only [FinDist.mixture_pmf, FinDist.pure_pmf, half]
    norm_num
  have hp2 : (FinDist.mixture half balancedExtremes (FinDist.pure 0)).pmf 1 = 0 := by
    simp only [FinDist.mixture_pmf, FinDist.pure_pmf, balancedExtremes, half]
    norm_num
  have hcomparison := (le_iff _ _).1 hm
  rw [hm1, hm2] at hcomparison
  simp only [tieBreak, hm1, hm2, hp1, hp2] at hcomparison
  norm_num at hcomparison

/-- Every expected-utility representation would preserve the reverse comparison as well. -/
theorem not_hasExpectedUtilityRepresentation :
    ¬ HasExpectedUtilityRepresentation ranking.toPreference :=
  fun h ↦ not_isMixtureIndependentOn_binary_degenerate
    (h.isMixtureIndependent.isMixtureIndependentOn _ _)

/-- The one-sided version of the restricted hypotheses admits a non-expected-utility preference. -/
example : ∃ R : CompletePreference (FinDist (Fin 3)),
    IsMixtureContinuousOn degenerate R.toPreference ∧
      IsMixtureIndependentOn degenerate binary R.toPreference ∧
        ¬ HasExpectedUtilityRepresentation R.toPreference :=
  ⟨ranking, isMixtureContinuousOn_degenerate,
    isMixtureIndependentOn_degenerate_univ.mono subset_rfl (Set.subset_univ _),
    not_hasExpectedUtilityRepresentation⟩

end MathEconLib.Decision.OneSidedIndependence
