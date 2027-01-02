/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Statistics.TwoWayContrast
import MathEconLibExamples.Econometrics.SyntheticDiD.Basic

/-!
# A result of #1371 from the shared two-way contrasts

The synthetic difference-in-differences weights are a two-way contrast, so they remove every
additive unit and date component. The statement is that of #1371.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Statistics MathEconLib.Examples.Econometrics

namespace DiDMigrationTest

open SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- The synthetic DiD weights: treated minus donors, times post minus pre. -/
noncomputable def sdid : C ⊕ I → B ⊕ A → ℝ := fun i t ↦
  Sum.elim (fun c ↦ -ω.pmf c) ν.pmf i * Sum.elim (fun b ↦ -l.pmf b) π.pmf t

theorem sdid_isTwoWayContrast : IsTwoWayContrast (sdid ω ν l π) :=
  isTwoWayContrast_mul
    (by rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib,
      FinDist.sum_one, neg_add_cancel])
    (by rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib,
      FinDist.sum_one, neg_add_cancel])

theorem contrast_eq_sum (Z : Panel C I B A) :
    contrast ω ν l π Z = ∑ i, ∑ t, sdid ω ν l π i t • Z i t := by
  simp only [contrast, sdid, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    FinDist.expect_eq_sum, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
    neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- `contrast_additive` in #1371. -/
theorem contrast_additive (u : C ⊕ I → ℝ) (v : B ⊕ A → ℝ) :
    contrast ω ν l π (additive u v) = 0 := by
  rw [contrast_eq_sum]
  exact (sdid_isTwoWayContrast ω ν l π).sum_smul_add_eq_zero u v

end DiDMigrationTest
