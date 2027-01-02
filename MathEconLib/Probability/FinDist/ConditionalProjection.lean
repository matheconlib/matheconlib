/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalExpect
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Bilinear
import MathEconLib.Probability.FinDist.Instruments
import Mathlib.Tactic.Abel

/-!
# Predicting an outcome from a report

A conditional mean is specified only on reports of positive probability. Its residual is
orthogonal to every function of the report. The excess squared loss of any predictor is
its mean squared distance from the conditional mean. In particular, refining a report
improves prediction exactly when it changes the conditional mean on the population support.

The outcome can take values in any real vector space, such as several outcomes or a vector of
moments. One identity for a bilinear pairing of two prediction errors covers cross moments, squared
loss, and loss with a weighting matrix. The statements for real outcomes are special cases.

The population is finite. The report type can be infinite.

The cross-moment identity follows Yuanhongde Wang's finite coarsening calculation (#2014).
The prediction and refinement results draw on Sven Hardy Benson's quadratic exposure and
randomized adjustment proofs (#2049 and #2100). The positive-cell formulation also covers
Victor Aguiar's zero convention in stratified difference in differences (#598).
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {Ω G H U V W : Type*} [Fintype Ω] [DecidableEq G]

/-- A report mean agrees with the conditional expectation on every positive-mass fiber.
Its values on null fibers are unrestricted. They have no effect on expectations under `d`, but they
can change the expectation of `m` under another law that gives those fibers positive probability.
Such an extrapolation needs a separate overlap or modeling assumption. -/
def IsFiberMean [AddCommMonoid V] [Module ℝ V] (d : FinDist Ω) (g : Ω → G) (Y : Ω → V)
    (m : G → V) : Prop :=
  ∀ j, ∀ hp : 0 < d.probEvent {i | g i = j}, (d.conditionalOn {i | g i = j} hp).expect Y = m j

/-- Using the unconditional mean on null fibers gives a report mean. -/
theorem isFiberMean_conditionalOnOrSelf [AddCommMonoid V] [Module ℝ V] (d : FinDist Ω)
    (g : Ω → G) (Y : Ω → V) :
    d.IsFiberMean g Y (fun j ↦ (d.conditionalOnOrSelf {i | g i = j}).expect Y) := by
  intro j hp
  rw [conditionalOn_eq_conditionalOnOrSelf _ _ hp]

/-- Two versions of a report mean agree at each positive-probability report. -/
theorem IsFiberMean.eq_of_pos [AddCommMonoid V] [Module ℝ V] {d : FinDist Ω} {g : Ω → G} {Y : Ω → V}
    {m m' : G → V} (hm : d.IsFiberMean g Y m) (hm' : d.IsFiberMean g Y m') (j : G)
    (hj : 0 < d.probEvent {i | g i = j}) : m j = m' j :=
  (hm j hj).symm.trans (hm' j hj)

/-- A fiber's probability times its mean is its contribution to the population mean. -/
theorem IsFiberMean.probEvent_smul [AddCommMonoid V] [Module ℝ V] {d : FinDist Ω} {g : Ω → G}
    {Y : Ω → V} {m : G → V} (hm : d.IsFiberMean g Y m) (j : G) :
    d.probEvent {i | g i = j} • m j = d.expect (fun i ↦ if g i = j then Y i else 0) := by
  refine Eq.trans ?_ (d.probEvent_smul_expect_conditionalOnOrSelf {i | g i = j} Y)
  rcases (d.probEvent_nonneg {i | g i = j}).eq_or_lt with h | h
  · rw [← h, zero_smul, zero_smul]
  · rw [← d.conditionalOn_eq_conditionalOnOrSelf _ h, hm j h]

section Module

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] {d : FinDist Ω} {g : Ω → G} {Y : Ω → V} {Z : Ω → W} {m : G → V} {n : G → W}

/-- A predictor is a conditional mean exactly when its error is orthogonal to every signed
function of the report. Testing the indicator of each cell suffices. -/
theorem isFiberMean_iff_forall_expect_smul :
    d.IsFiberMean g Y m ↔
      ∀ b : G → ℝ, d.expect (fun i ↦ b (g i) • (Y i - m (g i))) = 0 := by
  have hz (j : G) (hp : 0 < d.probEvent {i | g i = j}) :
      (d.conditionalOn {i | g i = j} hp).expect (fun i ↦ Y i - m (g i)) =
        (d.conditionalOn {i | g i = j} hp).expect Y - m j := by
    rw [expect_sub, expect_conditionalOn_of_forall_mem _ _ hp
      (f := fun i ↦ m (g i)) (c := m j) (fun i hi ↦ congrArg m hi)]
  constructor
  · intro hm b
    -- Only the range of the report needs to be finite.
    let k : Ω → Set.range g := Set.rangeFactorization g
    refine (d.forall_expect_instrument_smul_eq_zero_iff k (fun i ↦ Y i - m (g i))).mpr ?_
      (fun j ↦ b j.val)
    rintro ⟨j, hj⟩
    simpa only [k, Set.rangeFactorization, Subtype.mk.injEq] using
      fun hp ↦ (hz j hp).trans (sub_eq_zero.mpr (hm j hp))
  · intro h j hj
    have he := d.probEvent_smul_expect_conditionalOnOrSelf {i | g i = j}
      (fun i ↦ Y i - m (g i))
    rw [← d.conditionalOn_eq_conditionalOnOrSelf _ hj, hz j hj] at he
    have hb := h (fun r ↦ if r = j then 1 else 0)
    simp only [ite_smul, one_smul, zero_smul] at hb
    exact sub_eq_zero.mp ((smul_eq_zero.mp (he.trans hb)).resolve_left hj.ne')

/-- A report-dependent weight pairs equally with the outcome and its report mean. -/
theorem IsFiberMean.expect_smul_eq (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) • Y i) = d.expect (fun i ↦ b (g i) • m (g i)) := by
  simpa only [smul_sub, expect_sub, sub_eq_zero] using isFiberMean_iff_forall_expect_smul.mp hm b

/-- When averaging a weighted residual, only its conditional mean matters. -/
theorem IsFiberMean.weighted_residual_smul (hm : d.IsFiberMean g Y m) (r : G → V) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) • (Y i - r (g i))) =
      d.expect (fun i ↦ b (g i) • (m (g i) - r (g i))) := by
  simp only [smul_sub, expect_sub, hm.expect_smul_eq b]

/-- A residual is orthogonal to every vector-valued function of the report, in any bilinear
pairing. -/
theorem IsFiberMean.expect_bilin_residual_eq_zero (hm : d.IsFiberMean g Y m)
    (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (a : G → U) :
    d.expect (fun i ↦ B (a (g i)) (Y i - m (g i))) = 0 := by
  classical
  rw [expect_eq_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
    (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h := isFiberMean_iff_forall_expect_smul.mp hm (fun k ↦ if k = j then 1 else 0)
  simp only [expect_eq_sum, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    ← Finset.sum_filter] at h
  rw [← map_zero (B (a j)), ← h, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2, map_smul]

/-- **Loss decomposition.** In any bilinear pairing, the cross moment of two prediction errors is
that of the residuals plus that of the distances from the report means. For one outcome and an
inner product, this is the excess squared loss. Without predictors, it is the loss of a cross
moment under pooling. -/
theorem IsFiberMean.expect_bilin_sub_sub (hm : d.IsFiberMean g Y m) (hn : d.IsFiberMean g Z n)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] U) (a : G → V) (c : G → W) :
    d.expect (fun i ↦ B (Y i - a (g i)) (Z i - c (g i))) =
      d.expect (fun i ↦ B (Y i - m (g i)) (Z i - n (g i))) +
        d.expect (fun i ↦ B (m (g i) - a (g i)) (n (g i) - c (g i))) := by
  have h1 := hn.expect_bilin_residual_eq_zero B (m - a)
  have h2 := hm.expect_bilin_residual_eq_zero B.flip (n - c)
  rw [← add_zero (_ + _), ← add_zero (0 : U)]
  nth_rw 1 [← h1]
  rw [← h2, ← expect_add, ← expect_add, ← expect_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, LinearMap.flip_apply, map_sub, LinearMap.sub_apply]
  abel

variable [DecidableEq H] {p : H → V} {q : H → W}

/-- **Tower property.** A coarse prediction is a report mean of the fine prediction
exactly when it is a report mean of the original outcome. Null cells are unrestricted. -/
theorem IsFiberMean.tower_iff (hm : d.IsFiberMean g Y m) (k : G → H) :
    d.IsFiberMean (k ∘ g) (m ∘ g) p ↔ d.IsFiberMean (k ∘ g) Y p := by
  simp only [isFiberMean_iff_forall_expect_smul]
  exact forall_congr' fun b ↦
    iff_of_eq (congrArg (· = 0) (hm.weighted_residual_smul (p ∘ k) (b ∘ k)).symm)

/-- The change in the cross moment of the predictions under refinement equals the cross moment of
their changes. -/
theorem IsFiberMean.refinement_bilin_eq (hm : d.IsFiberMean g Y m) (hn : d.IsFiberMean g Z n)
    (k : G → H) (hp : d.IsFiberMean (k ∘ g) Y p) (hq : d.IsFiberMean (k ∘ g) Z q)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] U) :
    d.expect (fun i ↦ B (m (g i)) (n (g i))) - d.expect (fun i ↦ B (p (k (g i))) (q (k (g i)))) =
      d.expect (fun i ↦ B (m (g i) - p (k (g i))) (n (g i) - q (k (g i)))) := by
  rw [sub_eq_iff_eq_add]
  simpa only [Pi.zero_apply, sub_zero, Function.comp_apply] using
    ((hm.tower_iff k).mpr hp).expect_bilin_sub_sub ((hn.tower_iff k).mpr hq) B 0 0

/-- If the pairing of a vector with itself is nonnegative, refining the report does not lower the
second moment of the prediction. A general pairing has no such order. -/
theorem IsFiberMean.refinement_bilin_le {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ v, 0 ≤ B v v)
    (hm : d.IsFiberMean g Y m) (k : G → H) (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ B (p (k (g i))) (p (k (g i)))) ≤ d.expect (fun i ↦ B (m (g i)) (m (g i))) :=
  sub_nonneg.mp ((hm.refinement_bilin_eq hm k hp hp B).symm ▸ d.expect_nonneg _ fun _ ↦ hB _)

/-- **When refining has no value.** If the pairing of a vector with itself is nonnegative, refining
the report leaves the second moment of the prediction unchanged exactly when, at every state of
positive probability, the pairing of the change in the prediction with itself is zero. The
prediction can still change, in directions that the pairing ignores. -/
theorem IsFiberMean.refinement_bilin_eq_iff {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ v, 0 ≤ B v v)
    (hm : d.IsFiberMean g Y m) (k : G → H) (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ B (m (g i)) (m (g i))) = d.expect (fun i ↦ B (p (k (g i))) (p (k (g i)))) ↔
      ∀ i, 0 < d.pmf i → B (m (g i) - p (k (g i))) (m (g i) - p (k (g i))) = 0 := by
  rw [← sub_eq_zero, hm.refinement_bilin_eq hm k hp hp B]
  simp only [expect_eq_sum, smul_eq_mul, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (d.nonneg i) (hB _), Finset.mem_univ, true_implies, mul_eq_zero,
    (d.nonneg _).lt_iff_ne', ne_eq, or_iff_not_imp_left]

end Module

/-! ### Real outcomes -/

section Real

variable {d : FinDist Ω} {g : Ω → G} {Y Z : Ω → ℝ} {m n : G → ℝ}

/-- A fiber's probability times its mean is its contribution to the population mean. -/
theorem IsFiberMean.probEvent_mul (hm : d.IsFiberMean g Y m) (j : G) :
    d.probEvent {i | g i = j} * m j = d.expect (fun i ↦ if g i = j then Y i else 0) :=
  hm.probEvent_smul j

/-- A prediction error has zero expected product with every signed function of the report. -/
theorem IsFiberMean.expect_mul_residual_eq_zero (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 :=
  isFiberMean_iff_forall_expect_smul.mp hm b

/-- A predictor is a conditional mean exactly when its error is orthogonal to every
signed function of the report. Testing the indicator of each cell suffices. -/
theorem isFiberMean_iff :
    d.IsFiberMean g Y m ↔
      ∀ b : G → ℝ, d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 :=
  isFiberMean_iff_forall_expect_smul

/-- A report-dependent weight pairs equally with the outcome and its report mean. -/
theorem IsFiberMean.expect_mul_eq (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * Y i) = d.expect (fun i ↦ b (g i) * m (g i)) :=
  hm.expect_smul_eq b

/-- When averaging a weighted residual, only its conditional mean matters. -/
theorem IsFiberMean.weighted_residual (hm : d.IsFiberMean g Y m) (r b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * (Y i - r (g i))) =
      d.expect (fun i ↦ b (g i) * (m (g i) - r (g i))) :=
  hm.weighted_residual_smul r b

/-- The loss of a cross moment under pooling is the cross moment of the two residuals. -/
theorem IsFiberMean.expect_residual_mul_residual (hm : d.IsFiberMean g Y m)
    (hn : d.IsFiberMean g Z n) :
    d.expect (fun i ↦ Y i * Z i) - d.expect (fun i ↦ m (g i) * n (g i)) =
      d.expect (fun i ↦ (Y i - m (g i)) * (Z i - n (g i))) :=
  sub_eq_of_eq_add (by simpa only [LinearMap.mul_apply_apply, Pi.zero_apply, sub_zero] using
    hm.expect_bilin_sub_sub hn (LinearMap.mul ℝ ℝ) 0 0)

/-- The excess squared loss of a predictor is its mean squared distance from the report mean. -/
theorem IsFiberMean.sq_loss_eq (hm : d.IsFiberMean g Y m) (a : G → ℝ) :
    d.expect (fun i ↦ (Y i - a (g i)) ^ 2) =
      d.expect (fun i ↦ (Y i - m (g i)) ^ 2) +
      d.expect (fun i ↦ (m (g i) - a (g i)) ^ 2) := by
  simpa only [sq, LinearMap.mul_apply_apply] using
    hm.expect_bilin_sub_sub hm (LinearMap.mul ℝ ℝ) a a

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

/-- The increase in the second moment of the prediction under refinement equals
the expected squared change in predictions. -/
theorem IsFiberMean.refinement_gap_eq (hm : d.IsFiberMean g Y m) (k : G → H)
    (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) - d.expect (fun i ↦ p (k (g i)) ^ 2) =
      d.expect (fun i ↦ (m (g i) - p (k (g i))) ^ 2) := by
  simpa only [sq, LinearMap.mul_apply_apply] using
    hm.refinement_bilin_eq hm k hp hp (LinearMap.mul ℝ ℝ)

/-- A refinement preserves the second moment precisely when the two predictions
agree at every positive-mass state. -/
theorem IsFiberMean.refinement_gap_eq_zero_iff (hm : d.IsFiberMean g Y m) (k : G → H)
    (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) = d.expect (fun i ↦ p (k (g i)) ^ 2) ↔
      ∀ i, 0 < d.pmf i → m (g i) = p (k (g i)) := by
  simpa only [sq, LinearMap.mul_apply_apply, mul_self_eq_zero, sub_eq_zero] using
    hm.refinement_bilin_eq_iff (B := LinearMap.mul ℝ ℝ) mul_self_nonneg k hp

end Real

end MathEconLib.Probability.FinDist
