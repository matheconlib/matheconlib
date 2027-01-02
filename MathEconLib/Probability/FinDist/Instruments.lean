/-
Copyright (c) 2026 Raphael Coelho, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect

import MathEconLib.ForMathlib.Analysis.Convex.DotProduct
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite instruments and conditional means

An instrument is a real function of an observed signal. A moment is the expected product
of an instrument and a residual. Decomposing the moment by signal value gives the following.

* For a vector residual, all moments vanish exactly when each positive-probability
  signal value has zero conditional mean. A label of zero probability adds no condition.
* For a scalar residual and an interval of allowed instrument values in each cell, the
  exact moment range sums the smaller and larger weighted endpoints, respectively.
* For a scalar residual and instruments bounded by one, the largest absolute moment is the
  sum of absolute cell contributions. A sign instrument attains this bound. Refining a
  signal can only raise this maximum. The increase is strict exactly when some coarse
  cell combines positive and negative fine-cell contributions.

## References

Lars Peter Hansen and Kenneth J. Singleton (1982),
[Generalized Instrumental Variables Estimation of Nonlinear Rational Expectations Models](https://doi.org/10.2307/1911873),
section 2. We study finite population moments and their sharp bound.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]
    (d : FinDist Ω) (s : Ω → I)

section Vector

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Decompose a vector-valued moment by signal value. The event mass multiplies the
conditional mean, so the choice of fallback law on null events is immaterial. -/
theorem expect_instrument_smul [Fintype I] (e : Ω → V) (z : I → ℝ) :
    d.expect (fun ω ↦ z (s ω) • e ω) =
      ∑ i, z i • (d.probEvent {ω | s ω = i} •
        (d.conditionalOnOrSelf {ω | s ω = i}).expect e) := by
  simp_rw [probEvent_smul_expect_conditionalOnOrSelf, expect_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (s ω)]
  · simp only [Set.mem_ofPred, ite_true]
    exact smul_comm _ _ _
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Vanishing moments for all signal instruments characterize zero conditional means
on exactly the cells with positive probability. -/
theorem forall_expect_instrument_smul_eq_zero_iff [Finite I] (e : Ω → V) :
    (∀ z : I → ℝ, d.expect (fun ω ↦ z (s ω) • e ω) = 0) ↔
      ∀ i : I, ∀ hp : 0 < d.probEvent {ω | s ω = i},
        (d.conditionalOn {ω | s ω = i} hp).expect e = 0 := by
  let _ := Fintype.ofFinite I
  constructor
  · intro hall i hp
    have h := hall (fun j ↦ if j = i then 1 else 0)
    rw [d.expect_instrument_smul s e (fun j ↦ if j = i then 1 else 0),
      Finset.sum_eq_single i] at h
    · rw [ite_eq_left rfl, one_smul] at h
      exact (smul_eq_zero.mp h).resolve_left hp.ne'
    · intro j _ hj
      simp [hj]
    · simp
  · intro h z
    rw [expect_instrument_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases (d.probEvent_nonneg {ω | s ω = i}).eq_or_lt with hp | hp
    · rw [← hp, zero_smul, smul_zero]
    · rw [← d.conditionalOn_eq_conditionalOnOrSelf _ hp, h i hp, smul_zero, smul_zero]

end Vector

variable [Fintype I]

/-- The exact range of the instrument moment under separate lower and upper bounds in
each cell. Every value in the interval is attained. A null cell contributes zero. -/
theorem image_expect_instrument_mul_Icc (e : Ω → ℝ) (l u : I → ℝ) (h : l ≤ u) :
    let a := fun i ↦ d.probEvent {ω | s ω = i} *
      (d.conditionalOnOrSelf {ω | s ω = i}).expect e
    (fun z : I → ℝ ↦ d.expect (fun ω ↦ z (s ω) * e ω)) '' Set.Icc l u =
      Set.Icc (∑ i, min (a i * l i) (a i * u i)) (∑ i, max (a i * l i) (a i * u i)) := by
  intro a
  have he : (fun z : I → ℝ ↦ d.expect (fun ω ↦ z (s ω) * e ω)) =
      (fun z ↦ a ⬝ᵥ z) :=
    funext fun z ↦ (d.expect_instrument_smul s e z).trans (dotProduct_comm z a)
  rw [he, image_dotProduct_Icc_of_le a l u h]

private theorem exists_instrument_iff (e : Ω → ℝ) (x : ℝ) :
    (∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧ d.expect (fun ω ↦ z (s ω) * e ω) = x) ↔
      |x| ≤ ∑ i, |d.probEvent {ω | s ω = i} *
        (d.conditionalOnOrSelf {ω | s ω = i}).expect e| := by
  have himage := d.image_expect_instrument_mul_Icc s e (fun _ ↦ -1) (fun _ ↦ 1)
    (fun _ ↦ (neg_nonpos.mpr zero_le_one).trans zero_le_one)
  have hmin (a : ℝ) : min (-a) a = -|a| := by
    simpa only [neg_neg, abs_eq_max_neg] using min_neg_neg a (-a)
  have hmax (a : ℝ) : max (-a) a = |a| := by
    rw [max_comm, abs_eq_max_neg]
  simp only [mul_neg, mul_one, hmin, hmax, Finset.sum_neg_distrib] at himage
  rw [abs_le, ← Set.mem_Icc, ← himage]
  simp only [abs_le, forall_and, Set.mem_image, Set.mem_Icc, Pi.le_def]

/-- No instrument bounded by one can detect more than the sum of the absolute
contributions of the individual cells. -/
theorem abs_expect_instrument_mul_le (e : Ω → ℝ) {z : I → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |d.expect (fun ω ↦ z (s ω) * e ω)| ≤
      ∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e| :=
  (d.exists_instrument_iff s e _).mp ⟨z, hz, rfl⟩

/-- **Sharp instrument bound.** A sign instrument attains the sum of absolute cell
contributions, including when some signal values are never observed. -/
theorem isGreatest_abs_expect_instrument_mul (e : Ω → ℝ) :
    IsGreatest {r : ℝ | ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧
      |d.expect (fun ω ↦ z (s ω) * e ω)| = r}
      (∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e|) := by
  constructor
  · let R := ∑ i, |d.probEvent {ω | s ω = i} *
      (d.conditionalOnOrSelf {ω | s ω = i}).expect e|
    have hR : |R| = R := abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    obtain ⟨z, hz, he⟩ := (d.exists_instrument_iff s e R).mpr hR.le
    exact ⟨z, hz, (congrArg abs he).trans hR⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact d.abs_expect_instrument_mul_le s e hz

/-- A finer signal permits each instrument based on the coarser signal. -/
theorem sum_abs_cell_le_of_comp {J : Type*} [Fintype J] [DecidableEq J]
    (r : I → J) (e : Ω → ℝ) :
    (∑ j, |d.probEvent {ω | r (s ω) = j} *
      (d.conditionalOnOrSelf {ω | r (s ω) = j}).expect e|) ≤
      ∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e| := by
  obtain ⟨z, hz, he⟩ := (d.isGreatest_abs_expect_instrument_mul (r ∘ s) e).1
  exact he.symm.le.trans (d.abs_expect_instrument_mul_le s e (z := z ∘ r) fun i ↦ hz (r i))

/-- A coarsening retains the entire sharp bound exactly when no two fine cells
merged by the coarsening have contributions of opposite strict signs. Null cells do
not affect this criterion. -/
theorem sum_abs_cell_eq_of_comp_iff {J : Type*} [Fintype J] [DecidableEq J]
    (r : I → J) (e : Ω → ℝ) :
    let a := fun i ↦ d.probEvent {ω | s ω = i} *
      (d.conditionalOnOrSelf {ω | s ω = i}).expect e
    (∑ j, |d.probEvent {ω | r (s ω) = j} *
      (d.conditionalOnOrSelf {ω | r (s ω) = j}).expect e|) = ∑ i, |a i| ↔
      ∀ i k, r i = r k → 0 ≤ a i * a k := by
  let a := fun i ↦ d.probEvent {ω | s ω = i} *
    (d.conditionalOnOrSelf {ω | s ω = i}).expect e
  let b := fun j ↦ d.probEvent {ω | r (s ω) = j} *
    (d.conditionalOnOrSelf {ω | r (s ω) = j}).expect e
  have he (z : J → ℝ) : (∑ i, z (r i) * a i) = ∑ j, z j * b j :=
    (d.expect_instrument_smul s e (z ∘ r)).symm.trans
      (d.expect_instrument_smul (r ∘ s) e z)
  change (∑ j, |b j|) = ∑ i, |a i| ↔ ∀ i k, r i = r k → 0 ≤ a i * a k
  constructor
  · intro h i k hik
    let z := fun j ↦ if 0 ≤ b j then (1 : ℝ) else -1
    have hb (j) : z j * b j = |b j| := by
      unfold z
      split
      next hj => rw [one_mul, abs_of_nonneg hj]
      next hj => rw [neg_one_mul, abs_of_neg (not_le.mp hj)]
    have hsum : (∑ l, z (r l) * a l) = ∑ l, |a l| := by
      rw [he, ← h]
      exact Finset.sum_congr rfl fun j _ ↦ hb j
    have hle (l) : z (r l) * a l ≤ |a l| := by
      unfold z
      split
      · exact (one_mul _).le.trans (le_abs_self _)
      · exact (neg_one_mul _).le.trans (neg_le_abs _)
    have hz (l) : z (r l) * a l = |a l| :=
      (Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hle l)).mp hsum l (Finset.mem_univ _)
    have hi := hz i
    have hk := hz k
    rw [hik] at hi
    have hp : 0 ≤ z (r k) * a i * (z (r k) * a k) := by
      rw [hi, hk]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    unfold z at hp
    split at hp <;> simpa using hp
  · intro h
    classical
    let z := fun j ↦ if ∃ k, r k = j ∧ 0 < a k then (1 : ℝ) else -1
    have hz (i) : z (r i) * a i = |a i| := by
      unfold z
      split
      next hpos =>
        obtain ⟨k, hk, hk'⟩ := hpos
        rw [one_mul, abs_of_nonneg (nonneg_of_mul_nonneg_left (h i k hk.symm) hk')]
      next hneg =>
        rw [neg_one_mul, abs_of_nonpos (le_of_not_gt fun hi ↦ hneg ⟨i, rfl, hi⟩)]
    refine le_antisymm (d.sum_abs_cell_le_of_comp s r e) ?_
    calc
      _ = ∑ i, z (r i) * a i := Finset.sum_congr rfl fun i _ ↦ (hz i).symm
      _ = ∑ j, z j * b j := he z
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
        unfold z
        split
        · exact (one_mul _).le.trans (le_abs_self _)
        · exact (neg_one_mul _).le.trans (neg_le_abs _)

end MathEconLib.Probability.FinDist
