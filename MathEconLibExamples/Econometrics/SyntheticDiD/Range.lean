/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Convex
import Mathlib.Tactic.Ring

/-!
# Ranges of linear contrasts under moment constraints

Fixing any family of moments cuts out a closed subset of the finite probability
simplex. An anchor distribution makes that subset nonempty. A linear contrast
attains its endpoints, and mixtures of endpoint distributions attain every
intermediate value. This is a deterministic optimization statement.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- The exact range of a linear contrast on an anchored moment fiber is a closed interval.
The family of moment restrictions need not be finite. -/
theorem moment_range {B J : Type*} [Fintype B] (w : FinDist B)
    (x : B → J → ℝ) (f : B → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧
      (fun v : FinDist B ↦ v.expect f) ''
        {v : FinDist B | ∀ j, v.expect (fun i ↦ x i j) =
          w.expect (fun i ↦ x i j)} = Set.Icc lo hi := by
  let K : Set (FinDist B) :=
    {v | ∀ j, v.expect (fun i ↦ x i j) = w.expect (fun i ↦ x i j)}
  have hK : IsClosed K := by
    change IsClosed {v : FinDist B | ∀ j, _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦
      isClosed_eq (FinDist.continuous_expect (fun i ↦ x i j)) continuous_const
  apply FinDist.exists_expect_range_eq_Icc (K := K) ⟨w, fun _ ↦ rfl⟩ hK.isCompact _ f
  intro u hu v hv t j
  rw [FinDist.expect_mixture, hu j, hv j]
  simp only [smul_eq_mul]
  ring

end MathEconLib.Examples.Econometrics.SyntheticDiD
