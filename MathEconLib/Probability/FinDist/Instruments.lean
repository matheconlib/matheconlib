/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite instruments and conditional means

An instrument is a real function of an observed signal. A moment is the expected product
of an instrument and a residual. Its decomposition by signal value gives two consequences.

* For a vector residual, all moments vanish exactly when each positive-probability
  signal value has zero conditional mean. A label of zero probability adds no condition.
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

/-- Vanishing moments against all instruments force a zero conditional mean at
every signal value with positive probability. -/
theorem conditional_expect_eq_zero_of_forall_expect_instrument_smul_eq_zero
    (e : Ω → V) (h : ∀ z : I → ℝ, d.expect (fun ω ↦ z (s ω) • e ω) = 0)
    (i : I) (hp : 0 < d.probEvent {ω | s ω = i}) :
    (d.conditionalOn {ω | s ω = i} hp).expect e = 0 := by
  rw [d.conditionalOn_eq_conditionalOnOrSelf _ hp]
  apply (smul_eq_zero.mp _).resolve_left hp.ne'
  rw [d.probEvent_smul_expect_conditionalOnOrSelf]
  simpa [ite_smul] using h (fun j ↦ if j = i then 1 else 0)

/-- Vanishing moments for all signal instruments characterize zero conditional means
on exactly the cells with positive probability. -/
theorem forall_expect_instrument_smul_eq_zero_iff [Finite I] (e : Ω → V) :
    (∀ z : I → ℝ, d.expect (fun ω ↦ z (s ω) • e ω) = 0) ↔
      ∀ i : I, ∀ hp : 0 < d.probEvent {ω | s ω = i},
        (d.conditionalOn {ω | s ω = i} hp).expect e = 0 := by
  constructor
  · intro h
    exact d.conditional_expect_eq_zero_of_forall_expect_instrument_smul_eq_zero s e h
  · intro h z
    let _ := Fintype.ofFinite I
    rw [expect_instrument_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases (d.probEvent_nonneg {ω | s ω = i}).eq_or_lt with hp | hp
    · rw [← hp, zero_smul, smul_zero]
    · rw [← d.conditionalOn_eq_conditionalOnOrSelf _ hp, h i hp, smul_zero, smul_zero]

/-- Zero conditional means on every positive-probability cell force all instrument
moments to vanish. The realized signal values form a finite range, even when the
label type is infinite. -/
theorem forall_expect_instrument_smul_eq_zero_of_forall_conditional_expect_eq_zero
    (e : Ω → V)
    (h : ∀ i : I, ∀ hp : 0 < d.probEvent {ω | s ω = i},
      (d.conditionalOn {ω | s ω = i} hp).expect e = 0) :
    ∀ z : I → ℝ, d.expect (fun ω ↦ z (s ω) • e ω) = 0 := by
  intro z
  let t (ω : Ω) : Set.range s := ⟨s ω, ω, rfl⟩
  have ht (j : Set.range s) : {ω | t ω = j} = {ω | s ω = j.val} := by
    ext ω
    exact Subtype.ext_iff
  have hzero (j : Set.range s) (hj : 0 < d.probEvent {ω | t ω = j}) :
      (d.conditionalOn {ω | t ω = j} hj).expect e = 0 := by
    have hj' : 0 < d.probEvent {ω | s ω = j.val} := by simpa only [ht j] using hj
    have he : d.probEvent {ω | s ω = j.val} •
        (d.conditionalOnOrSelf {ω | s ω = j.val}).expect e = 0 := by
      rw [← d.conditionalOn_eq_conditionalOnOrSelf _ hj', h j.val hj', smul_zero]
    rw [d.probEvent_smul_expect_conditionalOnOrSelf] at he
    rw [d.conditionalOn_eq_conditionalOnOrSelf _ hj]
    apply (smul_eq_zero.mp _).resolve_left hj.ne'
    rw [d.probEvent_smul_expect_conditionalOnOrSelf]
    have hf (x : Ω) : t x = j ↔ s x = j.val := Subtype.ext_iff
    simpa only [Set.mem_ofPred_eq, hf] using he
  exact (d.forall_expect_instrument_smul_eq_zero_iff t e).mpr hzero (z ∘ Subtype.val)

end Vector

variable [Fintype I]

/-- No instrument bounded by one can detect more than the sum of the absolute
contributions of the individual cells. -/
theorem abs_expect_instrument_mul_le (e : Ω → ℝ) {z : I → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |d.expect (fun ω ↦ z (s ω) * e ω)| ≤
      ∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e| := by
  simp_rw [← smul_eq_mul]
  rw [expect_instrument_smul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hz i)

/-- **Sharp instrument bound.** A sign instrument attains the sum of absolute cell
contributions, including when some signal values are never observed. -/
theorem isGreatest_abs_expect_instrument_mul (e : Ω → ℝ) :
    IsGreatest {r : ℝ | ∃ z : I → ℝ, (∀ i, |z i| ≤ 1) ∧
      |d.expect (fun ω ↦ z (s ω) * e ω)| = r}
      (∑ i, |d.probEvent {ω | s ω = i} * (d.conditionalOnOrSelf {ω | s ω = i}).expect e|) := by
  constructor
  · let a (i : I) := d.probEvent {ω | s ω = i} *
        (d.conditionalOnOrSelf {ω | s ω = i}).expect e
    let z (i : I) : ℝ := if 0 ≤ a i then 1 else -1
    have hza (i) : z i * a i = |a i| := by
      unfold z
      split
      next h => rw [one_mul, abs_of_nonneg h]
      next h => rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    refine ⟨z, fun i ↦ ?_, ?_⟩
    · unfold z
      split <;> simp
    · have he : d.expect (fun ω ↦ z (s ω) * e ω) = ∑ i, z i * a i :=
        d.expect_instrument_smul s e z
      rw [he]
      simp_rw [hza]
      exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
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
