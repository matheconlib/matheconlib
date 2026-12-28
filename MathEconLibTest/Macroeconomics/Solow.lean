/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLibExamples
import Mathlib.Tactic.NormNum

/-!
# Solow example public-import pins and regression checks
-/

set_option linter.privateModule false

open MathEconLib.Examples.Macroeconomics.Solow

example (f : ℝ → ℝ) (s δ Γ k : ℝ)
    (hs : 0 ≤ s) (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hk : 0 ≤ k) (hf : 0 ≤ f k) :
    0 ≤ step f s δ Γ k :=
  step_nonneg f s δ Γ k hs hδ hΓ hk hf

example (f : ℝ → ℝ) (s δ Γ : ℝ) (hf : f 0 = 0) :
    Function.IsFixedPt (step f s δ Γ) 0 :=
  isFixedPt_zero f s δ Γ hf

example (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ) :
    Function.IsFixedPt (step f s δ Γ) k ↔ s * f k = (Γ - 1 + δ) * k :=
  isFixedPt_step_iff f s δ Γ k hΓ

example (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (h : Function.IsFixedPt (step f s δ Γ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k :=
  consumption_eq_of_isFixedPt f s δ Γ k hΓ h

example (s δ k : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt s δ 1) k ↔ k = 0 ∨ k = kStar s δ :=
  sqrt_isFixedPt_iff s δ k hs hδ hk

example (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    ∃! k : ℝ, 0 < k ∧ Function.IsFixedPt (step Real.sqrt s δ 1) k :=
  existsUnique_positive_fixedPt s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Function.IsFixedPt (step Real.sqrt s δ 1) (kStar s δ) :=
  isFixedPt_kStar s δ hs hδ

example (s t δ : ℝ) (hs : 0 ≤ s) (hst : s < t) (hδ : 0 < δ) :
    kStar s δ < kStar t δ :=
  kStar_lt s t δ hs hst hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = s * (1 - s) / δ :=
  cStar_eq s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ ≤ cStar (1 / 2) δ :=
  cStar_le_goldenRule s δ hs hδ

example (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = cStar (1 / 2) δ ↔ s = 1 / 2 :=
  cStar_eq_goldenRule_iff s δ hs hδ

-- Nonunit growth and a production function other than the square root.
example : Function.IsFixedPt (step (fun _ => 4) (1 / 2) (1 / 2) (3 / 2)) 2 := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  norm_num

example : consumption (fun _ => 4) (1 / 2) 2 = 2 := by
  have h : Function.IsFixedPt (step (fun _ => 4) (1 / 2) (1 / 2) (3 / 2)) 2 := by
    apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
    norm_num
  rw [consumption_eq_of_isFixedPt _ _ _ _ _ (by norm_num) h]
  norm_num

-- At these parameters zero is fixed as well.
example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) (3 / 2)) 0 := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  norm_num

-- With nonunit growth, k = 1/4 is a positive fixed point.
example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) (3 / 2)) (1 / 4) := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

example : consumption Real.sqrt (1 / 2) (1 / 4) = 1 / 4 := by
  unfold consumption
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

-- With shrinking effective labor, the break-even coefficient can vanish.
-- At zero saving and Γ = 1 - δ every capital stock is then a fixed point.
example (f : ℝ → ℝ) (k : ℝ) :
    Function.IsFixedPt (step f 0 (1 / 2) (1 / 2)) k := by
  apply (isFixedPt_step_iff _ _ _ _ _ (by norm_num)).2
  norm_num

-- Zero survives even at a positive saving share.
example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) 1) 0 :=
  isFixedPt_zero _ _ _ _ Real.sqrt_zero

example : Function.IsFixedPt (step Real.sqrt (1 / 2) (1 / 2) 1) 1 := by
  have h := isFixedPt_kStar (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have he : kStar (1 / 2) (1 / 2) = 1 := by norm_num [kStar]
  rw [he] at h
  exact h

example (k : ℝ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt 0 (1 / 2) 1) k ↔ k = 0 :=
  zeroSaving_isFixedPt_iff _ _ (by norm_num) hk

example : cStar 0 (1 / 2) = 0 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

-- Full saving also gives zero consumption on the selected branch.
example : cStar 1 (1 / 2) = 0 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example : kStar (1 / 2) (1 / 2) = 1 := by norm_num [kStar]

example : kStar (3 / 4) (1 / 2) = 9 / 4 := by norm_num [kStar]

example : cStar (1 / 2) (1 / 2) = 1 / 2 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example : cStar (3 / 4) (1 / 2) = 3 / 8 := by
  rw [cStar_eq _ _ (by norm_num) (by norm_num)]
  norm_num

example :
    kStar (1 / 2) (1 / 2) < kStar (3 / 4) (1 / 2) ∧
      cStar (3 / 4) (1 / 2) < cStar (1 / 2) (1 / 2) :=
  higherSaving_comparison
