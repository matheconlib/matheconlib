/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact mean-coverage / precision tradeoff for two finite hypotheses

Equal prior probability is assigned to hypotheses with observation laws `p` and `q`.
At each report, the confidence procedure may randomize between the two singleton regions
and the region containing both targets. These are labels 0, 1, 2 respectively.
The objective is normalized diameter: zero for a singleton, one for both targets.
An empty region is weakly dominated by a singleton for this objective and coverage.

The reduction is to a fractional covering problem. It concerns **average** failure
over the two hypotheses, not the uniform per-law coverage guarantee in Tetsuya Kaji's
MathEconLib #1958. Separate per-law coverage can be stronger. This is
a finite client, not a change to the general measure-theoretic inference API.
It uses the finite TV convention in Bo Cowgill's #1993, and the same resource-price
geometry as the AgriLib #23 reporting-budget problem with costs and gains swapped.
No novelty claim.
-/

@[expose] public noncomputable section

open BigOperators Set

namespace MathEconLib.Probability.FinDist.ConfidenceCover

variable {Z : Type*} [Fintype Z]

/-- Unconditional observation mass under the equal-prior mixture. -/
def obsMass (p q : FinDist Z) (z : Z) : ℝ := (p.pmf z + q.pmf z) / 2

/-- Unconditional error mass of an optimal singleton at an observation. -/
def errorMass (p q : FinDist Z) (z : Z) : ℝ := min (p.pmf z) (q.pmf z) / 2

/-- Probability of missing the first target under its own observation law. -/
def leftFailure (p : FinDist Z) (D : Z → FinDist (Fin 3)) : ℝ :=
  ∑ z, p.pmf z * (D z).pmf 1

/-- Probability of missing the second target under its own observation law. -/
def rightFailure (q : FinDist Z) (D : Z → FinDist (Fin 3)) : ℝ :=
  ∑ z, q.pmf z * (D z).pmf 0

/-- Average failure under two equally likely hypotheses. -/
def meanFailure (p q : FinDist Z) (D : Z → FinDist (Fin 3)) : ℝ :=
  ∑ z, (p.pmf z * (D z).pmf 1 + q.pmf z * (D z).pmf 0) / 2

/-- The fraction of the random region decisions that include both targets. -/
def wideFraction (D : Z → FinDist (Fin 3)) (z : Z) : unitInterval :=
  ⟨(D z).pmf 2, (D z).nonneg 2, (D z).pmf_le_one 2⟩

/-- Expected normalized diameter when the fraction of wide regions is `x`. -/
def wideCost (p q : FinDist Z) (x : Z → unitInterval) : ℝ :=
  ∑ z, obsMass p q z * (x z : ℝ)

/-- Error mass removed by making a fraction `x` of all regions wide. -/
def coverGain (p q : FinDist Z) (x : Z → unitInterval) : ℝ :=
  ∑ z, errorMass p q z * (x z : ℝ)

/-- The average failure is the mean of the two hypothesis-specific failures. -/
theorem meanFailure_eq_average (p q : FinDist Z) (D : Z → FinDist (Fin 3)) :
    meanFailure p q D = (leftFailure p D + rightFailure q D) / 2 := by
  simp only [meanFailure, leftFailure, rightFailure, ← Finset.sum_div,
    Finset.sum_add_distrib]

private theorem abs_sub_eq (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- Baseline singleton classification error is half of one minus TV. -/
theorem sum_errorMass_eq_tv (p q : FinDist Z) :
    (∑ z, errorMass p q z) = (1 - p.tv q) / 2 := by
  have h : (∑ z, |p.pmf z - q.pmf z|) =
      ∑ z, (p.pmf z + q.pmf z - 2 * min (p.pmf z) (q.pmf z)) :=
    Finset.sum_congr rfl fun z _ ↦ abs_sub_eq _ _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_one, q.sum_one,
    ← Finset.mul_sum] at h
  simp only [errorMass, ← Finset.sum_div, FinDist.tv]
  linarith

private theorem remaining_error (p q : FinDist Z) (x : Z → unitInterval) :
    (∑ z, errorMass p q z * (1 - (x z : ℝ))) =
      (1 - p.tv q) / 2 - coverGain p q x := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_errorMass_eq_tv, coverGain]

/-- Replacing the singleton choices of a randomized region with optimal
classification cannot increase its mean failure or change its width. -/
theorem meanFailure_ge_cover (p q : FinDist Z) (D : Z → FinDist (Fin 3)) :
    (1 - p.tv q) / 2 - coverGain p q (wideFraction D) ≤ meanFailure p q D := by
  rw [← remaining_error p q (wideFraction D), meanFailure]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hsum : (D z).pmf 0 + (D z).pmf 1 + (D z).pmf 2 = 1 := by
    have hz := (D z).sum_one
    rw [Fin.sum_univ_three] at hz
    exact hz
  have hrest : 1 - (D z).pmf 2 = (D z).pmf 0 + (D z).pmf 1 := by linarith
  change min (p.pmf z) (q.pmf z) / 2 * (1 - (D z).pmf 2) ≤
    (p.pmf z * (D z).pmf 1 + q.pmf z * (D z).pmf 0) / 2
  rw [hrest]
  have h0 := mul_le_mul_of_nonneg_right (min_le_right (p.pmf z) (q.pmf z))
    ((D z).nonneg 0)
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (p.pmf z) (q.pmf z))
    ((D z).nonneg 1)
  calc _ = (min (p.pmf z) (q.pmf z) * (D z).pmf 0 +
      min (p.pmf z) (q.pmf z) * (D z).pmf 1) / 2 := by ring
    _ ≤ _ := by linarith

/-- Give both targets with probability `x`; otherwise choose the more likely
singleton. Ties are resolved in favor of the first hypothesis. -/
def bayesRule (p q : FinDist Z) (x : Z → unitInterval) (z : Z) : FinDist (Fin 3) :=
  FinDist.mixture (x z) (FinDist.pure 2)
    (FinDist.pure (if q.pmf z ≤ p.pmf z then 0 else 1))

private theorem bayesRule_left (p q : FinDist Z) (x : Z → unitInterval) (z : Z) :
    (bayesRule p q x z).pmf 0 =
      if q.pmf z ≤ p.pmf z then 1 - (x z : ℝ) else 0 := by
  rw [bayesRule, FinDist.mixture_pmf]
  by_cases h : q.pmf z ≤ p.pmf z
  · simp only [ite_eq_left h]
    norm_num [FinDist.pure_pmf]
  · simp only [ite_eq_right h]
    norm_num [FinDist.pure_pmf]

private theorem bayesRule_right (p q : FinDist Z) (x : Z → unitInterval) (z : Z) :
    (bayesRule p q x z).pmf 1 =
      if q.pmf z ≤ p.pmf z then 0 else 1 - (x z : ℝ) := by
  rw [bayesRule, FinDist.mixture_pmf]
  by_cases h : q.pmf z ≤ p.pmf z
  · simp only [ite_eq_left h]
    norm_num [FinDist.pure_pmf]
  · simp only [ite_eq_right h]
    norm_num [FinDist.pure_pmf]

/-- Bayes completion realizes exactly the supplied wide-region fractions. -/
theorem bayesRule_wideFraction (p q : FinDist Z) (x : Z → unitInterval) :
    wideFraction (bayesRule p q x) = x := by
  funext z
  apply Subtype.ext
  change (bayesRule p q x z).pmf 2 = (x z : ℝ)
  rw [bayesRule, FinDist.mixture_pmf]
  by_cases h : q.pmf z ≤ p.pmf z
  · simp only [ite_eq_left h]
    norm_num [FinDist.pure_pmf]
  · simp only [ite_eq_right h]
    norm_num [FinDist.pure_pmf]

/-- For each allowed width profile the least mean failure is attained. -/
theorem meanFailure_bayesRule_eq (p q : FinDist Z) (x : Z → unitInterval) :
    meanFailure p q (bayesRule p q x) =
      (1 - p.tv q) / 2 - coverGain p q x := by
  rw [← remaining_error p q x, meanFailure]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [bayesRule_left, bayesRule_right]
  by_cases h : q.pmf z ≤ p.pmf z
  · simp only [ite_eq_left h, errorMass, min_eq_right h]
    ring
  · simp only [ite_eq_right h, errorMass, min_eq_left (le_of_not_ge h)]
    ring

/-- The exact fractional-cover feasibility reduction: an average failure
ceiling and mean width budget are achievable iff there is a box-constrained
vector of wide-region fractions with sufficient weighted error coverage. -/
theorem mean_coverage_iff_fractional_cover (p q : FinDist Z) (ε K : ℝ) :
    (∃ D : Z → FinDist (Fin 3), meanFailure p q D ≤ ε ∧
        wideCost p q (wideFraction D) ≤ K) ↔
      ∃ x : Z → unitInterval, (1 - p.tv q) / 2 - ε ≤ coverGain p q x ∧
        wideCost p q x ≤ K := by
  constructor
  · rintro ⟨D, hD, hK⟩
    exact ⟨wideFraction D, by linarith [meanFailure_ge_cover p q D], hK⟩
  · rintro ⟨x, hx, hK⟩
    refine ⟨bayesRule p q x, ?_, ?_⟩
    · rw [meanFailure_bayesRule_eq]
      linarith
    · rwa [bayesRule_wideFraction]

/-- Per-law failure ceilings imply the average ceiling. The converse is
not part of the fractional-cover criterion. -/
theorem meanFailure_le_of_per_law (p q : FinDist Z) (D : Z → FinDist (Fin 3))
    (ε : ℝ) (hp : leftFailure p D ≤ ε) (hq : rightFailure q D ≤ ε) :
    meanFailure p q D ≤ ε := by
  rw [meanFailure_eq_average]
  linarith

section Examples

/-- Construct a law on three labels from its three nonnegative masses. -/
def threeLaw (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : FinDist (Fin 3) :=
  ⟨fun z ↦ if z = 0 then a else if z = 1 then b else c,
    fun z ↦ by fin_cases z <;> norm_num <;> assumption,
    by simpa [Fin.sum_univ_succ, add_assoc] using hs⟩

private theorem threeLaw_apply (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (z : Fin 3) :
    threeLaw a b c ha hb hc hs z = if z = 0 then a else if z = 1 then b else c := rfl

/-- Experiment A's first hypothesis. -/
def pA : FinDist (Fin 3) := threeLaw (3 / 4) (1 / 4) 0
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Experiment A's second hypothesis. -/
def qA : FinDist (Fin 3) := threeLaw (1 / 4) (3 / 4) 0
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Experiment B has one indistinguishable and one revealing observation for P. -/
def pB : FinDist (Fin 3) := threeLaw (1 / 2) (1 / 2) 0
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Experiment B's other revealing observation identifies Q. -/
def qB : FinDist (Fin 3) := threeLaw (1 / 2) 0 (1 / 2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Identical TV, despite different confidence-width frontiers. -/
theorem same_tv : pA.tv qA = 1 / 2 ∧ pB.tv qB = 1 / 2 := by
  constructor
  · norm_num [FinDist.tv, pA, qA, threeLaw_apply, Fin.sum_univ_succ]
  · norm_num [FinDist.tv, pB, qB, threeLaw_apply, Fin.sum_univ_succ]

/-- Exact lower bound in A for 90% mean coverage. -/
theorem a_width_lower (D : Fin 3 → FinDist (Fin 3))
    (h : meanFailure pA qA D ≤ 1 / 10) :
    3 / 5 ≤ wideCost pA qA (wideFraction D) := by
  have hc := meanFailure_ge_cover pA qA D
  rw [same_tv.1] at hc
  have heq : wideCost pA qA (wideFraction D) =
      4 * coverGain pA qA (wideFraction D) := by
    norm_num [wideCost, coverGain, obsMass, errorMass, pA, qA, threeLaw_apply,
      Fin.sum_univ_succ]
    ring
  rw [heq]
  linarith

/-- Exact lower bound in B for 90% mean coverage. -/
theorem b_width_lower (D : Fin 3 → FinDist (Fin 3))
    (h : meanFailure pB qB D ≤ 1 / 10) :
    3 / 10 ≤ wideCost pB qB (wideFraction D) := by
  have hc := meanFailure_ge_cover pB qB D
  rw [same_tv.2] at hc
  have hcost : 2 * coverGain pB qB (wideFraction D) ≤
      wideCost pB qB (wideFraction D) := by
    have h1 := (wideFraction D 1).property.1
    have h2 := (wideFraction D 2).property.1
    norm_num [wideCost, coverGain, obsMass, errorMass, pB, qB, threeLaw_apply,
      Fin.sum_univ_succ]
    linarith
  linarith

/-- A's attaining region rule: widen three fifths at both informative labels. -/
def aRule (z : Fin 3) : FinDist (Fin 3) :=
  if z = 0 then threeLaw (2 / 5) 0 (3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  else if z = 1 then threeLaw 0 (2 / 5) (3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  else FinDist.pure 0

/-- B's attaining rule: randomize singleton choices equally at the
indistinguishable label; classify perfectly at the other labels. -/
def bRule (z : Fin 3) : FinDist (Fin 3) :=
  if z = 0 then threeLaw (1 / 5) (1 / 5) (3 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  else if z = 1 then FinDist.pure 0 else FinDist.pure 1

/-- A's lower bound is attained with 90% coverage under each law. -/
theorem a_attains :
    leftFailure pA aRule = 1 / 10 ∧ rightFailure qA aRule = 1 / 10 ∧
      wideCost pA qA (wideFraction aRule) = 3 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftFailure, rightFailure, wideCost, obsMass, wideFraction,
      pA, qA, aRule, threeLaw_apply, Fin.sum_univ_succ, FinDist.pure_pmf]

/-- B's smaller lower bound is attained with 90% coverage under each law. -/
theorem b_attains :
    leftFailure pB bRule = 1 / 10 ∧ rightFailure qB bRule = 1 / 10 ∧
      wideCost pB qB (wideFraction bRule) = 3 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftFailure, rightFailure, wideCost, obsMass, wideFraction,
      pB, qB, bRule, threeLaw_apply, Fin.sum_univ_succ, FinDist.pure_pmf]

/-- Equal TV does not determine the exact optimal mean width, even when
the optimal mean-coverage widths satisfy both separate coverage ceilings. -/
theorem same_tv_different_optimal_width :
    IsLeast {c : ℝ | ∃ D : Fin 3 → FinDist (Fin 3), meanFailure pA qA D ≤ 1 / 10 ∧
      wideCost pA qA (wideFraction D) = c} (3 / 5) ∧
    IsLeast {c : ℝ | ∃ D : Fin 3 → FinDist (Fin 3), meanFailure pB qB D ≤ 1 / 10 ∧
      wideCost pB qB (wideFraction D) = c} (3 / 10) := by
  constructor
  · constructor
    · exact ⟨aRule, meanFailure_le_of_per_law pA qA aRule _ a_attains.1.le
        a_attains.2.1.le, a_attains.2.2⟩
    · rintro c ⟨D, hD, rfl⟩
      exact a_width_lower D hD
  · constructor
    · exact ⟨bRule, meanFailure_le_of_per_law pB qB bRule _ b_attains.1.le
        b_attains.2.1.le, b_attains.2.2⟩
    · rintro c ⟨D, hD, rfl⟩
      exact b_width_lower D hD

/-- At 90% average coverage one law can still have 20% failure:
the Bayes tie is systematically resolved in favor of the first law. -/
theorem average_not_per_law :
    ∃ D : Unit → FinDist (Fin 3),
      meanFailure (FinDist.pure ()) (FinDist.pure ()) D = 1 / 10 ∧
        rightFailure (FinDist.pure ()) D = 1 / 5 := by
  let D : Unit → FinDist (Fin 3) := fun _ ↦ threeLaw (1 / 5) 0 (4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D, ?_, ?_⟩
  · rw [meanFailure_eq_average]
    norm_num [leftFailure, rightFailure, D, threeLaw_apply, FinDist.pure_pmf]
  · norm_num [rightFailure, D, threeLaw_apply, FinDist.pure_pmf]

end Examples

end MathEconLib.Probability.FinDist.ConfidenceCover
