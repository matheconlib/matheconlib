/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Conditional predictions through the public import

The signatures allow arbitrary report types. The examples distinguish a populated null
fiber from an unused label and compare pooling with informative and uninformative refinements.
-/

open MathEconLib.Probability

namespace MathEconLibTest.Probability.ConditionalProjection

section Signatures

variable {Ω G H : Type*} [Fintype Ω] [DecidableEq G] (d : FinDist Ω)
  (g : Ω → G) (Y Z : Ω → ℝ) (m n : G → ℝ) (hm : d.IsFiberMean g Y m)

example : d.IsFiberMean g Y m ↔
    ∀ j, ∀ hp : 0 < d.probEvent {i | g i = j}, (d.conditionalOn {i | g i = j} hp).expect Y = m j :=
  Iff.rfl

example : d.IsFiberMean g Y (fun j ↦ (d.conditionalOnOrSelf {i | g i = j}).expect Y) :=
  d.isFiberMean_conditionalOnOrSelf g Y

example (f h : Ω → ℝ) :
    d.expect (fun i ↦ (f i - h i) ^ 2) = 0 ↔ ∀ i, 0 < d.pmf i → f i = h i :=
  d.expect_sq_sub_eq_zero_iff f h

example : d.IsFiberMean g Y m ↔
    ∀ b : G → ℝ, d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 :=
  FinDist.isFiberMean_iff

include hm

example (hn : d.IsFiberMean g Y n) (j : G) (hj : 0 < d.probEvent {i | g i = j}) :
    m j = n j :=
  hm.eq_of_pos hn j hj

example (j : G) : d.probEvent {i | g i = j} * m j =
    d.expect (fun i ↦ if g i = j then Y i else 0) :=
  hm.probEvent_mul j

example (b : G → ℝ) : d.expect (fun i ↦ b (g i) * (Y i - m (g i))) = 0 :=
  hm.expect_mul_residual_eq_zero b

example (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * Y i) = d.expect (fun i ↦ b (g i) * m (g i)) :=
  hm.expect_mul_eq b

example (r b : G → ℝ) :
    d.expect (fun i ↦ b (g i) * (Y i - r (g i))) =
      d.expect (fun i ↦ b (g i) * (m (g i) - r (g i))) :=
  hm.weighted_residual r b

example (hn : d.IsFiberMean g Z n) :
    d.expect (fun i ↦ Y i * Z i) - d.expect (fun i ↦ m (g i) * n (g i)) =
      d.expect (fun i ↦ (Y i - m (g i)) * (Z i - n (g i))) :=
  hm.expect_residual_mul_residual hn

example (a : G → ℝ) :
    d.expect (fun i ↦ (Y i - a (g i)) ^ 2) =
      d.expect (fun i ↦ (Y i - m (g i)) ^ 2) + d.expect (fun i ↦ (m (g i) - a (g i)) ^ 2) :=
  hm.sq_loss_eq a

variable [DecidableEq H] (k : G → H) (p : H → ℝ)

example (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) - d.expect (fun i ↦ p (k (g i)) ^ 2) =
      d.expect (fun i ↦ (m (g i) - p (k (g i))) ^ 2) :=
  hm.refinement_gap_eq k hp

example (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ m (g i) ^ 2) = d.expect (fun i ↦ p (k (g i)) ^ 2) ↔
      ∀ i, 0 < d.pmf i → m (g i) = p (k (g i)) :=
  hm.refinement_gap_eq_zero_iff k hp

example : d.IsFiberMean (k ∘ g) (m ∘ g) p ↔ d.IsFiberMean (k ∘ g) Y p :=
  hm.tower_iff k

end Signatures

section Vector

variable {Ω G H U V W : Type*} [Fintype Ω] [DecidableEq G] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {d : FinDist Ω} {g : Ω → G}
  {Y : Ω → V} {Z : Ω → W} {m m' : G → V} {n : G → W}

example : d.IsFiberMean g Y (fun j ↦ (d.conditionalOnOrSelf {i | g i = j}).expect Y) :=
  d.isFiberMean_conditionalOnOrSelf g Y

example : d.IsFiberMean g Y m ↔
    ∀ b : G → ℝ, d.expect (fun i ↦ b (g i) • (Y i - m (g i))) = 0 :=
  FinDist.isFiberMean_iff_forall_expect_smul

example (hm : d.IsFiberMean g Y m) (hm' : d.IsFiberMean g Y m') (j : G)
    (hj : 0 < d.probEvent {i | g i = j}) : m j = m' j :=
  hm.eq_of_pos hm' j hj

example (hm : d.IsFiberMean g Y m) (j : G) :
    d.probEvent {i | g i = j} • m j = d.expect (fun i ↦ if g i = j then Y i else 0) :=
  hm.probEvent_smul j

example (hm : d.IsFiberMean g Y m) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) • Y i) = d.expect (fun i ↦ b (g i) • m (g i)) :=
  hm.expect_smul_eq b

example (hm : d.IsFiberMean g Y m) (r : G → V) (b : G → ℝ) :
    d.expect (fun i ↦ b (g i) • (Y i - r (g i))) =
      d.expect (fun i ↦ b (g i) • (m (g i) - r (g i))) :=
  hm.weighted_residual_smul r b

example (hm : d.IsFiberMean g Y m) (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (a : G → U) :
    d.expect (fun i ↦ B (a (g i)) (Y i - m (g i))) = 0 :=
  hm.expect_bilin_residual_eq_zero B a

example (hm : d.IsFiberMean g Y m) (hn : d.IsFiberMean g Z n) (B : V →ₗ[ℝ] W →ₗ[ℝ] U)
    (a : G → V) (c : G → W) :
    d.expect (fun i ↦ B (Y i - a (g i)) (Z i - c (g i))) =
      d.expect (fun i ↦ B (Y i - m (g i)) (Z i - n (g i))) +
        d.expect (fun i ↦ B (m (g i) - a (g i)) (n (g i) - c (g i))) :=
  hm.expect_bilin_sub_sub hn B a c

example [DecidableEq H] (hm : d.IsFiberMean g Y m) (k : G → H) (p : H → V) :
    d.IsFiberMean (k ∘ g) (m ∘ g) p ↔ d.IsFiberMean (k ∘ g) Y p :=
  hm.tower_iff k

example [DecidableEq H] (hm : d.IsFiberMean g Y m) (hn : d.IsFiberMean g Z n) (k : G → H)
    (p : H → V) (q : H → W) (hp : d.IsFiberMean (k ∘ g) Y p) (hq : d.IsFiberMean (k ∘ g) Z q)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] U) :
    d.expect (fun i ↦ B (m (g i)) (n (g i))) - d.expect (fun i ↦ B (p (k (g i))) (q (k (g i)))) =
      d.expect (fun i ↦ B (m (g i) - p (k (g i))) (n (g i) - q (k (g i)))) :=
  hm.refinement_bilin_eq hn k hp hq B

-- Squared loss for outcomes in an inner product space, such as several outcomes at once.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Ω → E} {m : G → E}
    (hm : d.IsFiberMean g Y m) (a : G → E) :
    d.expect (fun i ↦ ‖Y i - a (g i)‖ ^ 2) =
      d.expect (fun i ↦ ‖Y i - m (g i)‖ ^ 2) + d.expect (fun i ↦ ‖m (g i) - a (g i)‖ ^ 2) := by
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using
    hm.expect_bilin_sub_sub hm (innerₗ E) a a

-- Loss with a weighting matrix, as for a vector of moments. It need not be symmetric.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) {Y : Ω → ι → ℝ}
    {m : G → ι → ℝ} (hm : d.IsFiberMean g Y m) (a : G → ι → ℝ) :
    d.expect (fun i ↦ (Y i - a (g i)) ⬝ᵥ A.mulVec (Y i - a (g i))) =
      d.expect (fun i ↦ (Y i - m (g i)) ⬝ᵥ A.mulVec (Y i - m (g i))) +
        d.expect (fun i ↦ (m (g i) - a (g i)) ⬝ᵥ A.mulVec (m (g i) - a (g i))) := by
  simpa only [Matrix.toLinearMap₂'_apply'] using
    hm.expect_bilin_sub_sub hm (Matrix.toLinearMap₂' ℝ A) a a

example [DecidableEq H] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ v, 0 ≤ B v v)
    (hm : d.IsFiberMean g Y m) (k : G → H) (p : H → V) (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ B (p (k (g i))) (p (k (g i)))) ≤ d.expect (fun i ↦ B (m (g i)) (m (g i))) :=
  hm.refinement_bilin_le hB k hp

example [DecidableEq H] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ v, 0 ≤ B v v)
    (hm : d.IsFiberMean g Y m) (k : G → H) (p : H → V) (hp : d.IsFiberMean (k ∘ g) Y p) :
    d.expect (fun i ↦ B (m (g i)) (m (g i))) = d.expect (fun i ↦ B (p (k (g i))) (p (k (g i)))) ↔
      ∀ i, 0 < d.pmf i → B (m (g i) - p (k (g i))) (m (g i) - p (k (g i))) = 0 :=
  hm.refinement_bilin_eq_iff hB k hp

-- Two equally likely states have outcomes `(0, 1)` and `(0, -1)`. The prediction is the outcome if
-- the state is revealed, and zero if it is not. So the prediction changes in both states.
-- With the singular weighting matrix `diag(1, 0)`, the equality criterion holds, and revealing the
-- state leaves the second moment unchanged. With `diag(1, -1)`, the second moment falls by 1.
example : let d : FinDist (Fin 2) := FinDist.uniform
    let Y : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![0, -1]]
    let B := fun c : ℝ ↦ Matrix.toLinearMap₂' ℝ (Matrix.diagonal ![1, c])
    d.IsFiberMean id Y Y ∧ d.IsFiberMean ((fun _ ↦ ()) ∘ id) Y 0 ∧ (∀ i, Y i ≠ 0) ∧
      d.expect (fun i ↦ B 0 (Y i) (Y i)) = d.expect (fun _ ↦ B 0 0 0) ∧
      d.expect (fun i ↦ B (-1) (Y i) (Y i)) - d.expect (fun _ ↦ B (-1) 0 0) = -1 := by
  intro d Y B
  have hm : d.IsFiberMean id Y Y := by
    refine FinDist.isFiberMean_iff_forall_expect_smul.mpr fun b ↦ ?_
    simp [FinDist.expect_eq_sum]
  have hp : d.IsFiberMean ((fun _ ↦ ()) ∘ id) Y 0 := by
    refine FinDist.isFiberMean_iff_forall_expect_smul.mpr fun b ↦ ?_
    simp [d, Y, FinDist.expect_eq_sum, FinDist.pmf_eq_coe]
  have hB (u : Fin 2 → ℝ) : 0 ≤ B 0 u u := by
    simpa [B, Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct] using
      mul_self_nonneg (u 0)
  refine ⟨hm, hp, fun i h ↦ ?_, (hm.refinement_bilin_eq_iff hB (fun _ ↦ ()) hp).mpr fun i _ ↦ ?_,
    (hm.refinement_bilin_eq hm (fun _ ↦ ()) hp hp (B (-1))).trans ?_⟩
  · have := congrFun h 1
    fin_cases i <;> simp [Y] at this
  · fin_cases i <;>
      simp [B, Y, Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct]
  · norm_num [d, B, Y, FinDist.expect_eq_sum, FinDist.pmf_eq_coe, Matrix.toLinearMap₂'_apply',
      Matrix.mulVec_diagonal, dotProduct]

end Vector

-- Report 1 has an outcome but no mass. Report 2 has no outcome at all.
-- The two conventions give the same weighted prediction. Pooling preserves its second moment.
example :
    let d : FinDist (Fin 2) := FinDist.pure 0
    let g : Fin 2 → ℕ := Fin.val
    let Y : Fin 2 → ℝ := fun _ ↦ 3
    let m : ℕ → ℝ := fun j ↦ if j = 0 then 3 else 0
    let u := fun j ↦ (d.conditionalOnOrSelf {i | g i = j}).expect Y
    d.IsFiberMean g Y m ∧ d.IsFiberMean g Y u ∧
      (m 1 = 0 ∧ u 1 = 3) ∧ (m 2 = 0 ∧ u 2 = 3) ∧
      d.expect (fun i ↦ (-2 : ℝ) * m (g i)) = d.expect (fun i ↦ (-2 : ℝ) * u (g i)) ∧
      d.expect (fun i ↦ m (g i) ^ 2) = d.expect (fun _ ↦ (3 : ℝ) ^ 2) := by
  intro d g Y m u
  have hm : d.IsFiberMean g Y m := by
    intro j hp
    by_cases hj : j = 0
    · simp [m, hj, Y, FinDist.expect_const]
    · simp [d, g, FinDist.probEvent_eq_sum_ite, Fin.sum_univ_two, Ne.symm hj] at hp
  have hu : d.IsFiberMean g Y u := d.isFiberMean_conditionalOnOrSelf g Y
  refine ⟨hm, hu, ?_, ?_, ?_, ?_⟩
  · simp [m, u, Y, FinDist.expect_const]
  · simp [m, u, Y, FinDist.expect_const]
  · exact (hm.expect_mul_eq (fun _ ↦ -2)).symm.trans (hu.expect_mul_eq (fun _ ↦ -2))
  let k : ℕ → Unit := fun _ ↦ ()
  have hc : d.IsFiberMean (k ∘ g) Y (fun _ ↦ 3) := fun _ _ ↦ FinDist.expect_const _ _
  apply (hm.refinement_gap_eq_zero_iff k hc).mpr
  intro i hi
  by_cases h : i = 0
  · simp [m, g, h]
  · simp [d, Ne.symm h] at hi

-- Pooling opposite outcomes gives nonzero residuals that cancel even under a
-- negative report weight. Revealing the outcome reduces squared loss by one.
example :
    let d : FinDist (Fin 2) := FinDist.uniform
    let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
    d.expect (fun i ↦ (-3) * Y i) = 0 ∧
      d.expect (fun i ↦ (Y i - 0) ^ 2) = d.expect (fun i ↦ (Y i - Y i) ^ 2) + 1 := by
  intro d Y
  let k : Fin 2 → Unit := fun _ ↦ ()
  have hf : d.IsFiberMean id Y Y := by
    intro j hp
    exact d.expect_conditionalOn_of_forall_mem _ hp fun i hi ↦ congrArg Y hi
  have hc : d.IsFiberMean (k ∘ id) Y (fun _ ↦ 0) := by
    intro j hp
    cases j
    rw [FinDist.expect_conditionalOn_uniform]
    norm_num [k, Y, Fin.sum_univ_two, smul_eq_mul]
  constructor
  · simpa only [sub_zero] using hc.expect_mul_residual_eq_zero (fun _ ↦ -3)
  · have h : d.expect (fun i ↦ (Y i - 0) ^ 2) = 1 := by
      norm_num [d, Y, FinDist.expect, FinDist.uniform_pmf, Fin.sum_univ_two, smul_eq_mul]
    simpa only [Function.comp_apply, id_eq] using
      (hf.sq_loss_eq (fun _ ↦ 0)).trans (congrArg (_ + ·) h)

end MathEconLibTest.Probability.ConditionalProjection
