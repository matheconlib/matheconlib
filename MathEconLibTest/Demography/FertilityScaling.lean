/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Fertility scaling public-import pins and controls

Pins fix the public statements; controls check the one-age boundary case where the
intrinsic growth factor equals the fertility scale exactly, including scale one.
-/

set_option linter.privateModule false

open MathEconLib.Demography Finset

example (n : ℕ) (c : ℝ) (F s : ℕ → ℝ) (x : ℝ) :
    lotkaSum n (scaleFertility c F) s x = c * lotkaSum n F s x :=
  lotkaSum_scaleFertility n c F s x

example {n : ℕ} {F s : ℕ → ℝ} {c d lam mu : ℝ}
    (hnn : ∀ a ∈ range n, 0 ≤ F a * survivorship s a)
    (hpos : ∃ a ∈ range n, 0 < F a * survivorship s a)
    (hc : 0 < c) (hcd : c < d) (hlam : 0 < lam) (hmu : 0 < mu)
    (hroot_c : lotkaSum n (scaleFertility c F) s lam⁻¹ = 1)
    (hroot_d : lotkaSum n (scaleFertility d F) s mu⁻¹ = 1) :
    lam < mu :=
  lt_of_scaleFertility_lt hnn hpos hc hcd hlam hmu hroot_c hroot_d

-- Positive control: one age, unit fertility and survival, scale 2 has root 2.
example : lotkaSum 1 (scaleFertility 2 (fun _ => 1)) (fun _ => 1) (2 : ℝ)⁻¹ = 1 := by
  norm_num [lotkaSum, scaleFertility, survivorship]

-- Boundary control: scale 1 leaves the root at 1 (no strict gain at equality).
example : lotkaSum 1 (scaleFertility 1 (fun _ => 1)) (fun _ => 1) (1 : ℝ)⁻¹ = 1 := by
  norm_num [lotkaSum, scaleFertility, survivorship]

-- Falsifier control: scale 2 does not have root 1; the old root is not preserved.
example : lotkaSum 1 (scaleFertility 2 (fun _ => 1)) (fun _ => 1) (1 : ℝ)⁻¹ ≠ 1 := by
  norm_num [lotkaSum, scaleFertility, survivorship]

#print axioms lotkaSum_scaleFertility
#print axioms netReproduction_scaleFertility
#print axioms existsUnique_lotkaSum_scaleFertility_inv_eq_one
#print axioms lt_of_scaleFertility_lt
