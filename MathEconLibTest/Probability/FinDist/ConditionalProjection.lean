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

example (c : ℝ) (hc : d.IsFiberMean g Y (fun _ ↦ c)) : d.expect Y = c :=
  hc.expect_eq_of_const

include hm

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

end Signatures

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

-- On an infinite report space, 1 occurs only at a null state and 2 never occurs.
-- The value of 100 in the null state does not affect the common mean.
example :
    let d : FinDist Bool := FinDist.pure false
    let Y : Bool → ℝ := fun b ↦ if b then 100 else 3
    d.expect Y = 3 := by
  intro d Y
  let g : Bool → ℕ := fun b ↦ if b then 1 else 0
  apply FinDist.IsFiberMean.expect_eq_of_const (g := g)
  intro j hp
  by_cases hj : j = 0
  · apply FinDist.expect_conditionalOn_of_forall_mem
    intro i hi
    change g i = j at hi
    cases i <;> simp_all [g, Y]
  · simp [d, g, FinDist.probEvent_eq_sum_ite, Ne.symm hj] at hp

end MathEconLibTest.Probability.ConditionalProjection
