/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic

/-!
# Fixed-utility expenditure duality

When income equals the attained minimum expenditure at a utility target and every feasible bundle
with strictly higher utility exceeds that budget, the Marshallian and Hicksian demand
correspondences agree. The result retains all ties and applies to arbitrary feasible sets and
real-valued costs.
-/

public section

namespace MathEconLib.Choice

open Preferences

/-- If `m` is the attained minimum cost of achieving utility at least `a` in `C` and every bundle in
`C` with utility greater than `a` costs more than `m`, then utility maximizers subject to the budget
`m` are exactly the cost minimizers subject to the utility target `a`. -/
theorem maximizers_eq_expenditureMinimizers {X : Type*} (C : Set X) (k U : X → ℝ) {a m : ℝ}
    (hmin : IsLeast (k '' {x | x ∈ C ∧ a ≤ U x}) m)
    (hstrict : ∀ x ∈ C, a < U x → m < k x) :
    maximizers (Preference.ofUtility U) {x | x ∈ C ∧ k x ≤ m} =
      {x | x ∈ C ∧ a ≤ U x ∧ IsMinOn k {z | z ∈ C ∧ a ≤ U z} x} := by
  exact
    let ⟨w, hw, hkw⟩ := hmin.1
    have hwbudget : w ∈ {x | x ∈ C ∧ k x ≤ m} := ⟨hw.1, hkw.le⟩
    Set.ext fun x ↦ (mem_maximizers_ofUtility U).trans
      ⟨fun ⟨hx, hmax⟩ ↦
          have htarget : a ≤ U x := hw.2.trans (isMaxOn_iff.mp hmax w hwbudget)
          ⟨hx.1, htarget,
            isMinOn_iff.mpr fun z hz ↦ hx.2.trans (hmin.2 (Set.mem_image_of_mem k hz))⟩,
        fun ⟨hx, htarget, hcost⟩ ↦
          have hbudget : k x ≤ m := (isMinOn_iff.mp hcost w hw).trans_eq hkw
          ⟨⟨hx, hbudget⟩, isMaxOn_iff.mpr fun y hy ↦
            have hyU : U y ≤ a := le_of_not_gt fun h ↦ (hstrict y hy.1 h).not_ge hy.2
            hyU.trans htarget⟩⟩

end MathEconLib.Choice
