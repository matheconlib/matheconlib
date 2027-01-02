/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
import MathEconLib.Probability.FinDist.Instruments
import Mathlib.Tactic.Ring

/-!
# Predicting a real outcome from a report

A conditional mean is specified only on reports of positive probability. Its residual is
orthogonal to every function of the report. The excess squared loss of any predictor is
its mean squared distance from the conditional mean. In particular, refining a report
improves prediction exactly when it changes the conditional mean on the population support.

The population is finite. The report type can be infinite.

The cross-moment identity follows Yuanhongde Wang's finite coarsening calculation (#2014).
The prediction and refinement results draw on Sven Hardy Benson's quadratic exposure and
randomized adjustment proofs (#2049 and #2100). The positive-cell formulation also covers
Victor Aguiar's zero convention in stratified difference in differences (#598).
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {Ω G H : Type*} [Fintype Ω] [DecidableEq G]

/-- A report mean agrees with the conditional expectation on every positive-mass fiber.
Its values on null fibers are unrestricted. -/
def IsFiberMean (d : FinDist Ω) (g : Ω → G) (Y : Ω → ℝ) (m : G → ℝ) : Prop :=
  ∀ j, ∀ hp : 0 < d.probEvent {i | g i = j}, (d.conditionalOn {i | g i = j} hp).expect Y = m j

/-- Using the unconditional mean on null fibers gives a report mean. -/
theorem isFiberMean_conditionalOnOrSelf (d : FinDist Ω) (g : Ω → G) (Y : Ω → ℝ) :
    d.IsFiberMean g Y (fun j ↦ (d.conditionalOnOrSelf {i | g i = j}).expect Y) := by
  intro j hp
  rw [conditionalOn_eq_conditionalOnOrSelf _ _ hp]

variable {d : FinDist Ω} {g : Ω → G} {Y Z : Ω → ℝ} {m n : G → ℝ}

/-- A fiber's probability times its mean is its contribution to the population mean. -/
theorem IsFiberMean.probEvent_mul (hm : d.IsFiberMean g Y m) (j : G) :
    d.probEvent {i | g i = j} * m j = d.expect (fun i ↦ if g i = j then Y i else 0) := by
  refine Eq.trans ?_ (d.probEvent_smul_expect_conditionalOnOrSelf {i | g i = j} Y)
  rw [smul_eq_mul]
  rcases (d.probEvent_nonneg {i | g i = j}).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [← d.conditionalOn_eq_conditionalOnOrSelf _ h, hm j h]

/-- A prediction error has zero expected product with every signed function of the report. -/
theorem IsFiberMean.expect_mul_residual_eq_zero (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 := by
  have hz (j : G) (hp : 0 < d.probEvent {i | g i = j}) :
      (d.conditionalOn {i | g i = j} hp).expect (fun i ↦ Y i - m (g i)) = 0 := by
    rw [expect_sub, hm j hp, expect_conditionalOn_of_forall_mem _ _ hp
      (f := fun i ↦ m (g i)) (c := m j) (fun i hi ↦ congrArg m hi), sub_self]
  -- Only the range of the report needs to be finite.
  let k : Ω → Set.range g := Set.rangeFactorization g
  refine (d.forall_expect_instrument_smul_eq_zero_iff k (fun i ↦ Y i - m (g i))).mpr ?_
    (fun j ↦ b j.val)
  rintro ⟨j, hj⟩
  simpa only [k, Set.rangeFactorization, Subtype.mk.injEq] using hz j

/-- Two versions of a report mean agree at each positive-probability report. -/
theorem IsFiberMean.eq_of_pos (hm : d.IsFiberMean g Y m) (hn : d.IsFiberMean g Y n)
    (j : G) (hj : 0 < d.probEvent {i | g i = j}) : m j = n j :=
  (hm j hj).symm.trans (hn j hj)

/-- A predictor is a conditional mean exactly when its error is orthogonal to every
signed function of the report. Testing the indicator of each cell suffices. -/
theorem isFiberMean_iff :
    d.IsFiberMean g Y m ↔
      ∀ b : G → ℝ, d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 := by
  refine ⟨fun hm ↦ hm.expect_mul_residual_eq_zero, ?_⟩
  intro h j hj
  have hz := h (fun r ↦ if r = j then 1 else 0)
  have he := d.probEvent_smul_expect_conditionalOnOrSelf {i | g i = j}
    (fun i ↦ Y i - m (g i))
  rw [← d.conditionalOn_eq_conditionalOnOrSelf _ hj, expect_sub,
    d.expect_conditionalOn_of_forall_mem _ hj (f := fun i ↦ m (g i)) (c := m j)
      (fun i hi ↦ congrArg m hi), smul_eq_mul] at he
  have hzero := he.trans (by simpa only [ite_mul, one_mul, zero_mul, Set.mem_ofPred_eq] using hz :
    d.expect (fun i ↦ if g i = j then Y i - m (g i) else 0) = 0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hj.ne')

/-- A report-dependent weight pairs equally with the outcome and its report mean. -/
theorem IsFiberMean.expect_mul_eq (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * Y i) = d.expect (fun i ↦ b (g i) * m (g i)) := by
  simpa only [mul_sub, expect_sub, sub_eq_zero] using hm.expect_mul_residual_eq_zero b

/-- When averaging a weighted residual, only its conditional mean matters. -/
theorem IsFiberMean.weighted_residual (hm : d.IsFiberMean g Y m) (r b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * (Y i - r (g i))) =
      d.expect (fun i ↦ b (g i) * (m (g i) - r (g i))) := by
  simp only [mul_sub, expect_sub, hm.expect_mul_eq b]

/-- The loss of a cross moment under pooling is the cross moment of the two residuals. -/
theorem IsFiberMean.expect_residual_mul_residual (hm : d.IsFiberMean g Y m)
    (hn : d.IsFiberMean g Z n) :
    d.expect (fun i ↦ Y i * Z i) - d.expect (fun i ↦ m (g i) * n (g i)) =
      d.expect (fun i ↦ (Y i - m (g i)) * (Z i - n (g i))) := by
  have hy : d.expect (fun i ↦ Y i * n (g i)) = d.expect (fun i ↦ m (g i) * n (g i)) := by
    simpa only [mul_comm] using hm.expect_mul_eq n
  simp only [sub_mul, mul_sub, expect_sub, hy, hn.expect_mul_eq m]
  ring

/-- The excess squared loss of a predictor is its mean squared distance from the report mean. -/
theorem IsFiberMean.sq_loss_eq (hm : d.IsFiberMean g Y m) (a : G → ℝ) :
    d.expect (fun i ↦ (Y i - a (g i)) ^ 2) =
      d.expect (fun i ↦ (Y i - m (g i)) ^ 2) +
      d.expect (fun i ↦ (m (g i) - a (g i)) ^ 2) := by
  have hz := hm.expect_mul_residual_eq_zero (fun j ↦ 2 * (m j - a j))
  rw [← add_zero (_ + _), ← hz, ← expect_add, ← expect_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

/-- Mean squared distance vanishes precisely when predictions agree on the support. -/
theorem expect_sq_sub_eq_zero_iff (d : FinDist Ω) (f h : Ω → ℝ) :
    d.expect (fun i ↦ (f i - h i) ^ 2) = 0 ↔ ∀ i, 0 < d.pmf i → f i = h i := by
  rw [expect_eq_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (d.nonneg i) (sq_nonneg _))]
  constructor
  · intro hz i hi
    have he := (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left hi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro he i _
    rcases (d.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · simp [he i hi]

variable [DecidableEq H] {p : H → ℝ}

/-- **Tower property.** A coarse prediction is a report mean of the fine prediction
exactly when it is a report mean of the original outcome. Null cells are unrestricted. -/
theorem IsFiberMean.tower_iff (hm : d.IsFiberMean g Y m) (k : G → H) :
    d.IsFiberMean (k ∘ g) (m ∘ g) p ↔ d.IsFiberMean (k ∘ g) Y p := by
  rw [isFiberMean_iff, isFiberMean_iff]
  apply forall_congr'
  intro b
  exact iff_of_eq (congrArg (· = 0) (hm.weighted_residual (p ∘ k) (b ∘ k)).symm)

/-- The increase in the second moment of the prediction under refinement equals
the expected squared change in predictions. -/
theorem IsFiberMean.refinement_gap_eq (hm : d.IsFiberMean g Y m) (k : G → H)
    (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) - d.expect (fun i ↦ p (k (g i)) ^ 2) =
      d.expect (fun i ↦ (m (g i) - p (k (g i))) ^ 2) := by
  have hf := hm.expect_residual_mul_residual hm
  have hc := hp.expect_residual_mul_residual hp
  have h := hm.sq_loss_eq (p ∘ k)
  simp only [Function.comp_apply, ← sq] at hf hc h
  rw [← hf, ← hc] at h
  exact (sub_sub_sub_cancel_left _ _ _).symm.trans (sub_eq_of_eq_add' h)

/-- A refinement preserves the second moment precisely when the two predictions
agree at every positive-mass state. -/
theorem IsFiberMean.refinement_gap_eq_zero_iff (hm : d.IsFiberMean g Y m) (k : G → H)
    (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) = d.expect (fun i ↦ p (k (g i)) ^ 2) ↔
      ∀ i, 0 < d.pmf i → m (g i) = p (k (g i)) := by
  rw [← sub_eq_zero, hm.refinement_gap_eq k hp]
  exact d.expect_sq_sub_eq_zero_iff _ _

end MathEconLib.Probability.FinDist
