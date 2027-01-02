/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! # Public import tests for finite expected excess -/

open MathEconLib.Probability

namespace MathEconLibTest.Probability.FinDist.ShortfallThreshold

variable {ι : Type*} [Fintype ι] (d : FinDist ι) (x : ι → ℝ) (B k : ℝ)

example (hB : 0 ≤ B) : d.expect (fun i ↦ max (x i - d.shortfallThreshold x B) 0) = B :=
  d.expect_excess_threshold x B hB

example (hB : 0 ≤ B) :
    d.expect (fun i ↦ max (x i - k) 0) ≤ B ↔ d.shortfallThreshold x B ≤ k :=
  d.expect_excess_le_iff x B k hB

example (hB : 0 < B) :
    d.expect (fun i ↦ max (x i - k) 0) = B ↔ d.shortfallThreshold x B = k :=
  d.expect_excess_eq_iff x B k hB

example : d.shortfallThreshold x 0 ≤ k ↔ ∀ i, 0 < d.pmf i → x i ≤ k :=
  d.shortfallThreshold_zero_le_iff x k

-- At zero budget the null outcome of 100 does not force a cutoff above 2.
example : (FinDist.pure false).shortfallThreshold (fun i ↦ if i then 100 else 2) 0 = 2 := by
  apply le_antisymm
  · rw [FinDist.shortfallThreshold_zero_le_iff]
    intro i
    cases i <;> simp
  · have h := ((FinDist.pure false).shortfallThreshold_zero_le_iff
      (fun i ↦ if i then 100 else 2) _).mp le_rfl
    exact h false (by simp)

end MathEconLibTest.Probability.FinDist.ShortfallThreshold
