/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.LorenzIncrement
import Mathlib.Tactic.NormNum

/-!
# Exact endpoint-increment controls
-/

public section

open MathEconLib.Probability

namespace MathEconLibTest.LorenzIncrement

/-- Mere monotonicity does not imply the endpoint bound. -/
theorem monotone_counterexample :
    MonotoneOn (fun x : ℝ ↦ min x (1 / 2)) (Set.Icc 0 1) ∧
      min (1 / 2 : ℝ) (1 / 2) - min 0 (1 / 2) >
        min 1 (1 / 2) - min (max 0 (1 - 1 / 2)) (1 / 2) := by
  constructor
  · intro a _ b _ hab
    exact min_le_min hab le_rfl
  · norm_num [min_def, max_def]

private theorem sure_bottom (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (FinDist.pure () : FinDist Unit).bottomMass (fun _ ↦ 1) p = p := by
  obtain ⟨w, ⟨-, -, hws⟩, hB⟩ :=
    (FinDist.pure () : FinDist Unit).exists_mem_partialWeights_bottomMass_eq (fun _ ↦ 1) hp
  simpa [hB] using hws

/-- With a sure unit payoff, the least universal premium at error one quarter is
exactly one quarter. The native law, not a surrogate curve, is tested. -/
theorem sure_premium {W : ℝ} :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 4 →
      (FinDist.pure () : FinDist Unit).bottomMass (fun _ ↦ 1) b -
        (FinDist.pure () : FinDist Unit).bottomMass (fun _ ↦ 1) a ≤ W) ↔ 1 / 4 ≤ W := by
  rw [(FinDist.pure () : FinDist Unit).bottomMass_report_premium_iff
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [← (FinDist.pure () : FinDist Unit).bottomMass_one (fun _ ↦ 1), sure_bottom 1
    ⟨zero_le_one, le_rfl⟩]
  have h : max (0 : ℝ) (1 - 1 / 4) = 3 / 4 := by norm_num [max_def]
  rw [h, sure_bottom (3 / 4) (by constructor <;> norm_num)]
  norm_num

end MathEconLibTest.LorenzIncrement
