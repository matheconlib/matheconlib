/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Public signatures and an infinite, nonattaining menu for #488. -/

set_option linter.privateModule false

open MathEconLib NNReal

example {A : Type*} (M : Set A) (hM : M.Nonempty)
    (f g : A → ℝ) (hf : BddAbove (f '' M)) (hg : BddAbove (g '' M))
    (C : ℝ) (h : ∀ a ∈ M, |f a - g a| ≤ C) :
    |sSup (f '' M) - sSup (g '' M)| ≤ C :=
  abs_sSup_image_sub_le M hM f g hf hg C h

example {A X : Type*} [PseudoMetricSpace X]
    (M : Set A) (hM : M.Nonempty) (f : A → X → ℝ) (K : ℝ≥0)
    (hb : ∀ x, BddAbove ((fun a => f a x) '' M))
    (h : ∀ a ∈ M, LipschitzWith K (f a)) :
    LipschitzWith K (fun x => sSup ((fun a => f a x) '' M)) :=
  lipschitzWith_sSup_image M hM f K hb h

-- A strict upper bound on every feasible action need not be attained.
private theorem openMenu_bdd (x : ℝ) :
    BddAbove ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  refine ⟨x, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have h : a < 0 := ha
  linarith

private theorem openMenu_value (x : ℝ) :
    sSup ((fun a : ℝ => x + a) '' Set.Iio 0) = x := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨x - 1, -1, by change (-1 : ℝ) < 0; linarith, by ring⟩
    · rintro _ ⟨a, ha, rfl⟩
      have h : a < 0 := ha
      linarith
  · by_contra! h
    let a := (sSup ((fun a : ℝ => x + a) '' Set.Iio 0) - x) / 2
    have ha : a ∈ Set.Iio (0 : ℝ) := by
      change a < 0
      dsimp [a]
      linarith
    have hle := le_csSup (openMenu_bdd x)
      (Set.mem_image_of_mem (fun a : ℝ => x + a) ha)
    dsimp [a] at hle
    linarith

example (x : ℝ) :
    ∀ a ∈ Set.Iio (0 : ℝ), x + a < sSup ((fun a : ℝ => x + a) '' Set.Iio 0) := by
  intro a ha
  rw [openMenu_value]
  have h : a < 0 := ha
  linarith

-- The actual supremum theorem applies even though no action maximizes.
example :
    LipschitzWith 1 (fun x : ℝ => sSup ((fun a : ℝ => x + a) '' Set.Iio 0)) := by
  apply lipschitzWith_sSup_image (Set.Iio (0 : ℝ))
    (show (Set.Iio (0 : ℝ)).Nonempty from ⟨-1, by change (-1 : ℝ) < 0; linarith⟩)
    (fun a x : ℝ => x + a) 1 openMenu_bdd
  intro a _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show (x + a) - (y + a) = x - y by ring]
