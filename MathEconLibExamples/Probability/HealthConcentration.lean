/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Order.Prod.Lex.Basic

/-!
# How income bands change a health service concentration index

For a finite weighted population, rank by income and measure a separate variable such as service
use. Each income tie gets the midpoint of its mass interval. The ordinary relative concentration
index is twice the covariance of service use with this rank, divided by mean use.

When incomes are replaced by ordered bands, only comparisons within a band disappear.
`concentration_band_loss` gives the exact signed change, with no ordering assumption on use.
`band_comparison` gives a sufficient condition for the signed index not to increase: within
each band, strictly higher incomes on the support have weakly higher use. Equality then holds
exactly when every newly tied pair on the support has equal use. Original income ties are free.

When only the bands are known, `concentration_interval` bounds the deviation by a weighted
within-band absolute difference. With unrestricted within-band ranks, `attained_bounds`
realizes both ends by sorting on use or its negative. This asserts neither attainability of
every interior value nor sharpness under extra constraints such as known income ties.

Here observations and weights are fixed. The comparison is not about absolute values, sampling
bias, causal effects, the desirability of more use, or a bias-corrected estimator.

## References

Owen O'Donnell, Eddy van Doorslaer, Adam Wagstaff and Magnus Lindelow (2008),
*Analyzing Health Equity Using Household Survey Data*, chapter 8,
[Chapter 8](https://www.worldbank.org/content/dam/Worldbank/document/HDN/Health/HealthEquityCh8.pdf).
We take the population covariance convention and allow arbitrary positive-mass ties.

Philip Clarke and Tom Van Ourti (2010), *Calculating the concentration index when income is
grouped*, Journal of Health Economics 29(1).
[DOI](https://doi.org/10.1016/j.jhealeco.2009.11.011).
Motivation for the grouping question; we do not formalize the paper's correction methods.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Probability.HealthConcentration

section Basic

variable {I Y Z : Type*} [Fintype I] [LinearOrder Y] [LinearOrder Z]

/-- Signed comparison; tied incomes contribute zero, even with different service use. -/
def cmp (u v : Y) : ℝ := if v < u then 1 else if u < v then -1 else 0

/-- Swapping observations reverses the signed comparison. -/
theorem cmp_swap (u v : Y) : cmp v u = -cmp u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [cmp, h, not_lt.mpr h.le]
  · simp [cmp]
  · simp [cmp, h, not_lt.mpr h.le]

variable (μ : FinDist I) (y : I → Y) (h : I → ℝ)

/-- Mass strictly below one's income plus half the mass at precisely that income. -/
def midrank (i : I) : ℝ :=
  μ.expect (fun j ↦ if y j < y i then (1 : ℝ) else if y i = y j then 1/2 else 0)

/-- The ordinary relative concentration index. Use only with positive mean.
The health variable is not used to rank individuals. -/
def concentration : ℝ :=
  2 * (μ.expect (fun i ↦ h i * midrank μ y i) - μ.expect h * μ.expect (midrank μ y)) /
    μ.expect h

/-- An ordered pair's signed contribution. -/
def pairTerm (i j : I) : ℝ := (h i - h j) * cmp (y i) (y j)

private lemma mult (r : ℝ) (f : I → ℝ) :
    μ.expect (fun i ↦ r * f i) = r * μ.expect f :=
  μ.expect_smul r f

private lemma swap (f : I → I → ℝ) :
    μ.expect (fun i ↦ μ.expect (fun j ↦ f i j)) =
      μ.expect (fun i ↦ μ.expect (fun j ↦ f j i)) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Tied incomes have equal fractional ranks, including zero-weight records. -/
theorem midrank_tie {i j : I} (e : y i = y j) :
    midrank μ y i = midrank μ y j := by
  simp only [midrank, e]

/-- Averaging a comparison against a fresh draw yields the centered, doubled rank. -/
theorem mean_cmp (i : I) :
    μ.expect (fun j ↦ cmp (y i) (y j)) = 2 * midrank μ y i - 1 := by
  let f (j : I) : ℝ := if y j < y i then 1 else if y i = y j then 1/2 else 0
  have he (j : I) : cmp (y i) (y j) = 2 * f j - 1 := by
    rcases lt_trichotomy (y i) (y j) with a | a | a
    · norm_num [f, cmp, a, a.ne, not_lt.mpr a.le]
    · norm_num [f, cmp, a]
    · norm_num [f, cmp, a, a.ne', not_lt.mpr a.le]
  simp only [he, FinDist.expect_sub, mult, FinDist.expect_const]
  rfl

/-- The population midrank has mean one half, with arbitrary atomic weights and ties. -/
theorem mean_midrank : μ.expect (midrank μ y) = 1 / 2 := by
  have e := swap μ (fun i j ↦ cmp (y i) (y j))
  have w (i j : I) : cmp (y j) (y i) = (-1 : ℝ) * cmp (y i) (y j) := by
    rw [cmp_swap, neg_one_mul]
  conv_rhs at e =>
    arg 2
    ext i
    arg 2
    ext j
    rw [w i j]
  simp only [mult, mean_cmp, FinDist.expect_sub, FinDist.expect_const] at e
  linarith

private theorem pair_mean :
    μ.expect (fun i ↦ μ.expect (pairTerm y h i)) =
      2 * μ.expect (fun i ↦ h i * (2 * midrank μ y i - 1)) := by
  have e := swap μ (fun i j ↦ h j * cmp (y i) (y j))
  have w (i j : I) : h i * cmp (y j) (y i) = (-1 : ℝ) * (h i * cmp (y i) (y j)) := by
    rw [cmp_swap, mul_neg, neg_one_mul]
  conv_rhs at e =>
    arg 2
    ext i
    arg 2
    ext j
    rw [w i j]
  simp only [mult, mean_cmp] at e
  change μ.expect (fun i ↦ μ.expect (fun j ↦ pairTerm y h i j)) = _
  simp only [pairTerm, sub_mul, FinDist.expect_sub, mult, mean_cmp]
  rw [e]
  ring

/-- Covariance normalization equals the average signed pair difference divided by twice
the mean. The pair average uses two independent draws, with replacement. -/
theorem concentration_pairs (hm : 0 < μ.expect h) :
    concentration μ y h =
      μ.expect (fun i ↦ μ.expect (pairTerm y h i)) / (2 * μ.expect h) := by
  rw [concentration, mean_midrank, pair_mean]
  have e (i : I) : h i * (2 * midrank μ y i - 1) =
      2 * (h i * midrank μ y i) - h i := by ring
  simp only [e, FinDist.expect_sub, mult]
  field_simp

variable (band : Y → Z)

/-- The only contribution suppressed by banding arises from observations in the same band. -/
def lost (i j : I) : ℝ :=
  if band (y i) = band (y j) then pairTerm y h i j else 0

omit [Fintype I] in
/-- A monotone recoding loses precisely the term from a pair it assigns to the same band. -/
theorem pair_loss (hb : Monotone band) (i j : I) :
    pairTerm y h i j - pairTerm (band ∘ y) h i j = lost y h band i j := by
  by_cases e : band (y i) = band (y j)
  · simp [lost, pairTerm, cmp, e]
  rcases lt_trichotomy (y i) (y j) with a | a | a
  · have b := lt_of_le_of_ne (hb a.le) e
    simp [lost, pairTerm, cmp, e, a, b, not_lt.mpr a.le, not_lt.mpr b.le]
  · exact (e (congrArg band a)).elim
  · have b := lt_of_le_of_ne (hb a.le) (Ne.symm e)
    simp [lost, pairTerm, cmp, e, a, b]

/-- Exact signed effect of grouping. No monotonicity of health outcomes is required. -/
theorem concentration_band_loss (hm : 0 < μ.expect h) (hb : Monotone band) :
    concentration μ y h - concentration μ (band ∘ y) h =
      μ.expect (fun i ↦ μ.expect (lost y h band i)) / (2 * μ.expect h) := by
  rw [concentration_pairs μ y h hm, concentration_pairs μ (band ∘ y) h hm, ← sub_div,
    ← FinDist.expect_sub]
  congr 1
  apply congrArg μ.expect
  funext i
  rw [← FinDist.expect_sub]
  exact congrArg μ.expect (funext (pair_loss y h band hb i))

/-- Only within-band, strict income comparisons on the support need to be concordant. -/
def ConcordantWithin : Prop :=
  ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → band (y i) = band (y j) → y i < y j → h i ≤ h j

omit [LinearOrder Z] in
private theorem pair_nn (hc : ConcordantWithin μ y h band) (i j : I)
    (hi : 0 < μ.pmf i) (hj : 0 < μ.pmf j) (e : band (y i) = band (y j)) :
    0 ≤ pairTerm y h i j := by
  rcases lt_trichotomy (y i) (y j) with a | a | a
  · simp only [pairTerm, cmp, ite_eq_right (not_lt.mpr a.le), ite_eq_left a, mul_neg,
      mul_one, neg_sub]
    exact sub_nonneg.mpr (hc i j hi hj e a)
  · simp [pairTerm, cmp, a]
  · simp only [pairTerm, cmp, ite_eq_left a, mul_one]
    exact sub_nonneg.mpr (hc j i hj hi e.symm a)

/-- Weighted expectation of a support-nonnegative function vanishes exactly when it is
zero on the positive-mass support. Values elsewhere may have either sign. -/
private lemma ex_zero {f : I → ℝ} (hn : ∀ i, 0 < μ.pmf i → 0 ≤ f i) :
    0 ≤ μ.expect f ∧ (μ.expect f = 0 ↔ ∀ i, 0 < μ.pmf i → f i = 0) := by
  have term (i : I) (_ : i ∈ Finset.univ) : 0 ≤ μ.pmf i * f i := by
    rcases (μ.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · exact mul_nonneg hi.le (hn i hi)
  rw [FinDist.expect_eq_sum]
  simp only [smul_eq_mul]
  refine ⟨Finset.sum_nonneg term, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg term]
  constructor
  · intro e i hi
    exact (mul_eq_zero.mp (e i (Finset.mem_univ i))).resolve_left hi.ne'
  · intro e i _
    rcases (μ.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [e i hi, mul_zero]

/-- For within-band concordant utilization, grouping cannot raise the index. Equality holds iff
every newly tied pair with positive mass has equal utilization. Old ties are unrestricted. -/
theorem band_comparison (hm : 0 < μ.expect h) (hb : Monotone band)
    (hc : ConcordantWithin μ y h band) :
    concentration μ (band ∘ y) h ≤ concentration μ y h ∧
      (concentration μ y h = concentration μ (band ∘ y) h ↔
      ∀ i j, 0 < μ.pmf i → 0 < μ.pmf j → y i ≠ y j →
        band (y i) = band (y j) → h i = h j) := by
  have inn (i : I) (hi : 0 < μ.pmf i) :=
    ex_zero μ (f := lost y h band i) (fun j hj ↦ by
      unfold lost
      split
      · exact pair_nn μ y h band hc i j hi hj (by assumption)
      · exact le_rfl)
  have out := ex_zero μ (f := fun i ↦ μ.expect (lost y h band i))
    (fun i hi ↦ (inn i hi).1)
  rw [← sub_nonneg, ← sub_eq_zero, concentration_band_loss μ y h band hm hb]
  have hd : 0 < 2 * μ.expect h := by positivity
  refine ⟨div_nonneg out.1 hd.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hd.ne', out.2]
  constructor
  · intro e i j hi hj ne same
    have z := (inn i hi).2.mp (e i hi) j hj
    rw [lost, ite_eq_left same, pairTerm] at z
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp z).resolve_right
    rcases lt_or_gt_of_ne ne with a | a
    · simp [cmp, not_lt.mpr a.le, a]
    · simp [cmp, a]
  · intro e i hi
    apply (inn i hi).2.mpr
    intro j hj
    by_cases same : band (y i) = band (y j)
    · by_cases ne : y i = y j
      · simp [lost, pairTerm, cmp, ne]
      · simp [lost, pairTerm, e i j hi hj ne same]
    · simp [lost, same]

end Basic

section SharpBounds

variable {I Y Z : Type*} [Fintype I] [LinearOrder Y] [LinearOrder Z]
  (μ : FinDist I) (b : I → Z) (h : I → ℝ)

/-- Absolute difference in use, counting only pairs recorded in the same band. -/
def spread (i j : I) : ℝ :=
  if b i = b j then |h i - h j| else 0

/-- Worst possible absolute change when the only income information is the ordered band. -/
def radius : ℝ :=
  μ.expect (fun i ↦ μ.expect (spread b h i)) / (2 * μ.expect h)

private lemma ex_neg (f : I → ℝ) :
    μ.expect (fun i ↦ -f i) = -μ.expect f := by
  have e := μ.expect_sub (fun _ ↦ (0 : ℝ)) f
  simpa [FinDist.expect_const] using e

private lemma neg_radius :
    -radius μ b h =
      μ.expect (fun i ↦ μ.expect (fun j ↦ -spread b h i j)) / (2 * μ.expect h) := by
  simp only [radius, ex_neg, neg_div]

omit [Fintype I] in
/-- A pair's signed contribution can be lost only within a band. -/
theorem lost_bound (y : I → Y) (band : Y → Z) (i j : I) :
    |lost y h band i j| ≤ spread (band ∘ y) h i j := by
  by_cases same : band (y i) = band (y j)
  · simp only [lost, spread, same, Function.comp_apply, ↓reduceIte, pairTerm, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by unfold cmp; split_ifs <;> norm_num)
  · simp [lost, spread, same]

/-- Sharp bound using the observed bands only, without within-band monotonicity. -/
theorem concentration_interval (y : I → Y) (band : Y → Z)
    (hm : 0 < μ.expect h) (hb : Monotone band) :
    |concentration μ y h - concentration μ (band ∘ y) h| ≤
      radius μ (band ∘ y) h := by
  rw [abs_le, concentration_band_loss μ y h band hm hb, neg_radius]
  have hd : 0 ≤ 2 * μ.expect h := by positivity
  constructor
  · apply div_le_div_of_nonneg_right _ hd
    exact μ.expect_mono _ _ fun i ↦ μ.expect_mono _ _ fun j ↦
      (abs_le.mp (lost_bound h y band i j)).1
  · apply div_le_div_of_nonneg_right _ hd
    exact μ.expect_mono _ _ fun i ↦ μ.expect_mono _ _ fun j ↦
      (abs_le.mp (lost_bound h y band i j)).2

/-- Rank first by the observed band, then by a freely chosen within-band score. -/
def refineBy (s : I → ℝ) (i : I) : Z ×ₗ ℝ := toLex (b i, s i)

/-- Recover the observed band from the lexicographic rank. -/
def project (x : Z ×ₗ ℝ) : Z := (ofLex x).1

omit [Fintype I] in
private theorem extremal_pair (i j : I) :
    lost (refineBy b h) h project i j = spread b h i j ∧
    lost (refineBy b (-h)) h project i j = -spread b h i j := by
  by_cases e : b i = b j
  · rcases lt_trichotomy (h i) (h j) with a | a | a
    · simp [lost, project, refineBy, pairTerm, cmp, spread, e, Prod.Lex.toLex_lt_toLex,
        a, not_lt.mpr a.le, abs_of_neg (sub_neg.mpr a)]
    · simp [lost, project, refineBy, pairTerm, spread, e, a]
    · simp [lost, project, refineBy, pairTerm, cmp, spread, e, Prod.Lex.toLex_lt_toLex,
        a, not_lt.mpr a.le, abs_of_pos (sub_pos.mpr a)]
  · simp [lost, project, refineBy, spread, e]

/-- Both endpoint values are obtained by more detailed rankings that preserve band order. -/
theorem attained_bounds (hm : 0 < μ.expect h) :
    concentration μ (refineBy b h) h - concentration μ b h = radius μ b h ∧
    concentration μ (refineBy b (-h)) h - concentration μ b h = -radius μ b h := by
  have hp : Monotone (project (Z := Z)) := Prod.Lex.monotone_fst_ofLex
  constructor
  · exact (concentration_band_loss μ (refineBy b h) h project hm hp).trans (by
      unfold radius
      congr 1
      exact congrArg μ.expect (funext fun i ↦ congrArg μ.expect
        (funext fun j ↦ (extremal_pair b h i j).1)))
  · rw [neg_radius]
    exact (concentration_band_loss μ (refineBy b (-h)) h project hm hp).trans (by
      congr 1
      exact congrArg μ.expect (funext fun i ↦ congrArg μ.expect
        (funext fun j ↦ (extremal_pair b h i j).2)))

end SharpBounds

end MathEconLib.Examples.Probability.HealthConcentration
