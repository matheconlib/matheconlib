/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.BinaryRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erasing a symmetric binary experiment

A fair bit is reported correctly with probability `1/2 + t`. After the report is erased,
guessing the replayed report loses exactly `t`, attaining the Brier recovery bound.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Probability.BinaryRecovery

namespace MathEconLib.Probability.BinaryErasure

/-- The joint law of a constant garbled signal and a fair fine bit. -/
noncomputable def erasedFairSignal : FinDist (Unit × Bool) :=
  ⟨fun _ => 1 / 2, by
    constructor
    · intro i
      norm_num
    · rw [Fintype.sum_prod_type]
      simp⟩

@[simp] theorem erasedFairSignal_apply (zy : Unit × Bool) : erasedFairSignal zy = 1 / 2 := rfl

/-- The conditional report law given the bit. Symmetry also gives the posterior kernel. -/
noncomputable def channel (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (b : Bool) :
    FinDist Bool :=
  ⟨fun y => if y = b then 1 / 2 + t else 1 / 2 - t, by
    constructor
    · intro y
      by_cases h : y = b <;> simp only [h, ↓reduceIte] <;> linarith
    · rw [Fintype.sum_bool]
      cases b <;> simp <;> ring⟩

/-- Bayes' joint-mass identity for the fair prior and fair report marginal. -/
theorem fair_joint (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (b y : Bool) :
    1 / 2 * channel t ht hu b y = erasedFairSignal ((), y) * channel t ht hu y b := by
  cases b <;> cases y <;> rfl

/-- Both joint TV and the gain from guessing the original report attain the bound. -/
theorem erasure_sharp (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    let w := erasedFairSignal
    let p := channel t ht hu
    coarsePosteriorTV w p = t ∧ brierRewardDrop w p = 2 * t ^ 2 ∧
      (∑ zy : Unit × Bool, (bitSignalMass w (fun i => p i.2 true) zy.2 zy -
        bitSignalMass w (fun i => coarsePosterior w p i.1) zy.2 zy)) = t := by
  have hp (y : Bool) : channel t ht hu y true = if y then 1 / 2 + t else 1 / 2 - t := by
    cases y <;> rfl
  have hq (z : Unit) : coarsePosterior erasedFairSignal (channel t ht hu) z = 1 / 2 := by
    unfold coarsePosterior
    simp only [Fintype.sum_bool, erasedFairSignal_apply, hp,
      Bool.false_eq_true, ite_false, ite_true]
    ring
  dsimp only
  rw [coarsePosteriorTV_eq, brierRewardDrop_eq]
  simp only [hq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, bitSignalMass,
    erasedFairSignal_apply, hp, Bool.false_eq_true, ite_false, ite_true]
  rw [show (1 / 2 - t) - 1 / 2 = -t by ring, show (1 / 2 + t) - 1 / 2 = t by ring,
    abs_neg, abs_of_nonneg ht]
  exact ⟨by ring, by ring, by ring⟩

end MathEconLib.Probability.BinaryErasure
