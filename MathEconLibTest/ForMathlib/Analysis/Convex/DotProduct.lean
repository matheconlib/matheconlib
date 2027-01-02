/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Dot products on symmetric boxes

Check the public signature, mixed signs with a fixed coordinate, and a box of zero width.
-/

open Set

example {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hr : 0 ≤ r) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc (-r) r =
      Icc (-(∑ i, |w i| * r i)) (∑ i, |w i| * r i) :=
  image_dotProduct_Icc w r hr

example :
    (fun e : Fin 3 → ℝ ↦ ![2, -1, 5] ⬝ᵥ e) '' Icc (-![3, 1, 0]) ![3, 1, 0] =
      Icc (-7) 7 := by
  rw [image_dotProduct_Icc _ _ (by intro i; fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_succ]

example {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc (-(0 : ι → ℝ)) 0 = {0} := by
  rw [image_dotProduct_Icc w 0 le_rfl]
  simp
