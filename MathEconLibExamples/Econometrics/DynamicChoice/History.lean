/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# History dependence from permanent heterogeneity

A permanent type has binary choice propensity `p`. Conditional on that type,
two choices are independent with the same propensity. Their unconditional
association is exactly the weighted variance of `p`. Thus history dependence
can arise without a causal effect of the first action on the second propensity.

The constructed one-lag transition law matches all four two-period probabilities.
A third choice can separate these two specific explanations. The result
imposes no identification claim for unrestricted utility processes.

See Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge, 2025),
[chapter 7](https://doi.org/10.1017/9781009512749.011) and
[chapter 12](https://doi.org/10.1017/9781009512749.017).
The author's preprint, sections 7.1, 7.4 and 12.2–12.3, distinguishes
self-selection from state dependence and discusses permanent unobserved types.
https://tomasz.scholars.harvard.edu/sites/g/files/omnuum5871/files/tomasz/files/manuscript_01.pdf
-/

@[expose] public section
noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.DynamicChoice.History

variable {T : Type*} [Fintype T]

/-- Unconditional probability of action A. -/
def marginal (d : FinDist T) (p : T → ℝ) : ℝ := d.expect p

/-- Probability of A in both periods under conditional independence given type. -/
def repeatProb (d : FinDist T) (p : T → ℝ) : ℝ := d.expect (fun t => p t ^ 2)

/-- Variance of the permanent type's propensity. -/
def propensityVariance (d : FinDist T) (p : T → ℝ) : ℝ :=
  d.expect (fun t => (p t - marginal d p) ^ 2)

/-- Serial association is exactly the variance of permanent propensities.
The algebraic identity holds even without probability bounds on `p`. -/
theorem repeat_sub_marginal_sq (d : FinDist T) (p : T → ℝ) :
    repeatProb d p - marginal d p ^ 2 = propensityVariance d p := by
  have he : (fun t => (p t - marginal d p) ^ 2) =
      (fun t => p t ^ 2 - (2 * marginal d p) * p t + marginal d p ^ 2) := by
    funext t
    ring
  unfold propensityVariance
  rw [he]
  change _ = d.expect ((fun t => p t ^ 2 - (2 * marginal d p) * p t) +
    (fun _ => marginal d p ^ 2))
  rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_sub]
  have hm := d.expect_smul (2 * marginal d p) p
  change d.expect (fun t => (2 * marginal d p) * p t) =
    (2 * marginal d p) * d.expect p at hm
  rw [hm]
  unfold repeatProb marginal
  ring

theorem propensityVariance_nonneg (d : FinDist T) (p : T → ℝ) :
    0 ≤ propensityVariance d p :=
  d.expect_nonneg _ (fun _ => sq_nonneg _)

/-- Positive heterogeneity produces positive serial association. -/
theorem marginal_sq_lt_repeat (d : FinDist T) (p : T → ℝ)
    (hv : 0 < propensityVariance d p) : marginal d p ^ 2 < repeatProb d p := by
  have := repeat_sub_marginal_sq d p
  linarith

/-- Conditional probability of A after A. -/
def afterA (d : FinDist T) (p : T → ℝ) : ℝ := repeatProb d p / marginal d p

/-- Conditional probability of A after the other action. -/
def afterOther (d : FinDist T) (p : T → ℝ) : ℝ :=
  (marginal d p - repeatProb d p) / (1 - marginal d p)

/-- Difference in the observed conditional choice probabilities. -/
theorem conditional_gap (d : FinDist T) (p : T → ℝ)
    (h0 : marginal d p ≠ 0) (h1 : 1 - marginal d p ≠ 0) :
    afterA d p - afterOther d p =
      propensityVariance d p / (marginal d p * (1 - marginal d p)) := by
  rw [← repeat_sub_marginal_sq]
  unfold afterA afterOther
  field_simp [h0, h1]
  ring

/-- With both first-period actions possible, positive variance gives strict history dependence. -/
theorem afterOther_lt_afterA (d : FinDist T) (p : T → ℝ)
    (hm : marginal d p ∈ Set.Ioo (0 : ℝ) 1)
    (hv : 0 < propensityVariance d p) : afterOther d p < afterA d p := by
  have h1 : 0 < 1 - marginal d p := sub_pos.mpr hm.2
  have hg := conditional_gap d p hm.1.ne' h1.ne'
  have := div_pos hv (mul_pos hm.1 h1)
  linarith

/-- Bernoulli mass: `true` denotes action A. -/
def binaryMass (q : ℝ) (a : Bool) : ℝ := if a then q else 1 - q

/-- Joint mass under independent repeated choices conditional on permanent type. -/
def jointMass (d : FinDist T) (p : T → ℝ) (a b : Bool) : ℝ :=
  d.expect (fun t => binaryMass (p t) a * binaryMass (p t) b)

/-- The four mixture cells sum to one. -/
theorem jointMass_sum_one (d : FinDist T) (p : T → ℝ) :
    ∑ ab : Bool × Bool, jointMass d p ab.1 ab.2 = 1 := by
  unfold jointMass FinDist.expect
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, d.pmf t := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, binaryMass,
        Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
      ring
    _ = 1 := d.sum_one

/-- The actual two-period distribution, with conditional independence encoded
by the product of the two Bernoulli masses inside each type. -/
def jointLaw (d : FinDist T) (p : T → ℝ)
    (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1) : FinDist (Bool × Bool) := by
  refine ⟨fun ab => jointMass d p ab.1 ab.2, ?_, jointMass_sum_one d p⟩
  intro ab
  apply d.expect_nonneg
  intro t
  have hb (a : Bool) : 0 ≤ binaryMass (p t) a := by
    cases a <;> simp only [binaryMass, Bool.false_eq_true, ↓reduceIte]
    · exact sub_nonneg.mpr (hp t).2
    · exact (hp t).1
  exact mul_nonneg (hb ab.1) (hb ab.2)

/-- A one-lag model with initial probability `q` and transition probabilities `rA`, `rOther`. -/
def markovMass (q rA rOther : ℝ) (a b : Bool) : ℝ :=
  binaryMass q a * binaryMass (if a then rA else rOther) b

/-- All four two-period cells agree with a one-lag model. Probability bounds on
its parameters are supplied separately by `transition_mem`. -/
theorem two_period_equivalence (d : FinDist T) (p : T → ℝ)
    (h0 : marginal d p ≠ 0) (h1 : 1 - marginal d p ≠ 0) (a b : Bool) :
    jointMass d p a b = markovMass (marginal d p) (afterA d p) (afterOther d p) a b := by
  have hcross : d.expect (fun t => p t * (1 - p t)) = marginal d p - repeatProb d p := by
    have he : (fun t => p t * (1 - p t)) = (fun t => p t - p t ^ 2) := by
      funext t; ring
    rw [he, FinDist.expect_sub]
    rfl
  have hother : d.expect (fun t => (1 - p t) * (1 - p t)) =
      1 - marginal d p - (marginal d p - repeatProb d p) := by
    have he : (fun t => (1 - p t) * (1 - p t)) =
        (fun t => (1 - p t) - p t * (1 - p t)) := by funext t; ring
    rw [he, FinDist.expect_sub, FinDist.expect_sub, FinDist.expect_const, hcross]
    rfl
  cases a <;> cases b <;>
    simp only [jointMass, markovMass, binaryMass, Bool.false_eq_true, ↓reduceIte]
  · rw [hother]; unfold afterOther; field_simp [h0, h1]
  · simp_rw [mul_comm (1 - p _)]; rw [hcross]
    unfold afterOther; field_simp [h0, h1]
  · rw [hcross]; unfold afterA; field_simp [h0, h1]
  · simp_rw [← pow_two]; change repeatProb d p = _
    unfold afterA; field_simp [h0, h1]

/-- The matched transition probabilities are genuine probabilities whenever
propensities are probabilities and both initial actions have positive mass. -/
theorem transition_mem (d : FinDist T) (p : T → ℝ)
    (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hm : marginal d p ∈ Set.Ioo (0 : ℝ) 1) :
    afterA d p ∈ Set.Icc (0 : ℝ) 1 ∧ afterOther d p ∈ Set.Icc (0 : ℝ) 1 := by
  have hr0 : 0 ≤ repeatProb d p := d.expect_nonneg _ (fun _ => sq_nonneg _)
  have hrm : repeatProb d p ≤ marginal d p :=
    d.expect_mono _ _ (fun t => by nlinarith [(hp t).1, (hp t).2])
  have hlo : 2 * marginal d p - 1 ≤ repeatProb d p := by
    have h := d.expect_nonneg (fun t => (1 - p t) ^ 2) (fun _ => sq_nonneg _)
    have he : (fun t => (1 - p t) ^ 2) =
        (fun t => (p t ^ 2 - p t) + (1 - p t)) := by funext t; ring
    rw [he] at h
    change 0 ≤ d.expect ((fun t => p t ^ 2 - p t) + (fun t => 1 - p t)) at h
    rw [FinDist.expect_add, FinDist.expect_sub, FinDist.expect_sub, FinDist.expect_const] at h
    change 0 ≤ repeatProb d p - marginal d p + (1 - marginal d p) at h
    linarith
  have h1 : 0 < 1 - marginal d p := sub_pos.mpr hm.2
  exact ⟨⟨div_nonneg hr0 hm.1.le, (div_le_one hm.1).mpr hrm⟩,
    ⟨div_nonneg (sub_nonneg.mpr hrm) h1.le, (div_le_one h1).mpr (by linarith)⟩⟩

/-- A concrete mixture: equally likely types with propensities 1/4 and 3/4.
The observed rates are 5/8 after A and 3/8 after the other action. -/
theorem two_type_example :
    let d := FinDist.uniform (α := Bool)
    let p := fun t : Bool => if t then (3 / 4 : ℝ) else 1 / 4
    marginal d p = 1 / 2 ∧ repeatProb d p = 5 / 16 ∧
      propensityVariance d p = 1 / 16 ∧ afterA d p = 5 / 8 ∧
      afterOther d p = 3 / 8 := by
  norm_num [marginal, repeatProb, propensityVariance, afterA, afterOther,
    FinDist.expect, FinDist.uniform_pmf, Fintype.sum_bool]

/-- Excess probability of three consecutive A choices relative to the
stationary one-lag model that matches the first two observations. -/
theorem third_gap (d : FinDist T) (p : T → ℝ) (hm : marginal d p ≠ 0) :
    d.expect (fun t => p t ^ 3) - marginal d p * afterA d p ^ 2 =
      d.expect (fun t => p t * (p t - afterA d p) ^ 2) := by
  have he : (fun t => p t * (p t - afterA d p) ^ 2) =
      (fun t => p t ^ 3 - 2 * afterA d p * p t ^ 2 + afterA d p ^ 2 * p t) := by
    funext t
    ring
  rw [he]
  change _ = d.expect ((fun t => p t ^ 3 - 2 * afterA d p * p t ^ 2) +
    (fun t => afterA d p ^ 2 * p t))
  rw [FinDist.expect_add, FinDist.expect_sub]
  have lin (c : ℝ) (f : T → ℝ) : d.expect (fun t => c * f t) = c * d.expect f :=
    d.expect_smul c f
  rw [lin _ p, lin _ (fun t => p t ^ 2)]
  change _ = _ - 2 * afterA d p * repeatProb d p + afterA d p ^ 2 * marginal d p
  unfold afterA
  field_simp
  ring

/-- With nonnegative propensities the one-lag fit weakly underpredicts AAA. -/
theorem third_ge (d : FinDist T) (p : T → ℝ) (hm : marginal d p ≠ 0)
    (hp : ∀ t, 0 ≤ p t) :
    marginal d p * afterA d p ^ 2 ≤ d.expect (fun t => p t ^ 3) := by
  apply sub_nonneg.mp
  rw [third_gap d p hm]
  exact d.expect_nonneg _ (fun t => mul_nonneg (hp t) (sq_nonneg _))

end MathEconLib.Examples.Econometrics.DynamicChoice.History
