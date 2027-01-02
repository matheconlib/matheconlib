/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Vanishing squared distance under a finite law

This support criterion is shared by conditional prediction and portfolio risk.
The proof from #1597 uses Victor Xiao's ordered-expectation equality (#953).
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α)

/-- The expected squared distance of two functions is zero exactly when they agree on
every outcome in the support. -/
lemma expect_norm_sub_sq_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (f g : α → E) :
    d.expect (fun a ↦ ‖f a - g a‖ ^ 2) = 0 ↔ ∀ a ∈ d.support, f a = g a := by
  let sqResidual := fun a ↦ ‖f a - g a‖ ^ 2
  have hle : ∀ a ∈ d.support, (fun _ : α ↦ (0 : ℝ)) a ≤ sqResidual a :=
    fun a _ ↦ sq_nonneg _
  calc
    d.expect sqResidual = 0 ↔ d.expect (fun _ : α ↦ (0 : ℝ)) = d.expect sqResidual := by
      rw [d.expect_const, eq_comm]
    _ ↔ ∀ a ∈ d.support, (0 : ℝ) = sqResidual a :=
      d.expect_eq_expect_iff_of_le_on_support hle
    _ ↔ ∀ a ∈ d.support, f a = g a :=
      forall_congr' fun a ↦ forall_congr' fun _ ↦
        eq_comm.trans (sq_eq_zero_iff.trans (norm_eq_zero.trans sub_eq_zero))

end MathEconLib.Probability.FinDist
