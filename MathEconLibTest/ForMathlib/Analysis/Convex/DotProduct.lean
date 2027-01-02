/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Dot products on finite boxes

Check both public signatures and the effect of mixed signs, one-sided bounds and fixed coordinates.
-/

open Set

example {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hr : 0 ≤ r) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc (-r) r =
      Icc (-(∑ i, |w i| * r i)) (∑ i, |w i| * r i) :=
  image_dotProduct_Icc w r hr

example {ι : Type*} [Fintype ι] (w l u : ι → ℝ) (h : l ≤ u) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc l u =
      Icc (∑ i, min (w i * l i) (w i * u i)) (∑ i, max (w i * l i) (w i * u i)) :=
  image_dotProduct_Icc_of_le w l u h

example :
    (fun e : Fin 3 → ℝ ↦ ![2, -1, 5] ⬝ᵥ e) '' Icc (-![3, 1, 0]) ![3, 1, 0] =
      Icc (-7) 7 := by
  rw [image_dotProduct_Icc _ _ (by intro i; fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_succ]

example {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (fun e : ι → ℝ ↦ w ⬝ᵥ e) '' Icc (-(0 : ι → ℝ)) 0 = {0} := by
  rw [image_dotProduct_Icc w 0 le_rfl]
  simp

-- The negative weight selects the upper bound at the minimum. The fixed coordinate adds ten.
example :
    (fun e : Fin 3 → ℝ ↦ ![2, -1, 5] ⬝ᵥ e) '' Icc ![0, 1, 2] ![3, 4, 2] =
      Icc 6 15 := by
  rw [image_dotProduct_Icc_of_le _ _ _ (by intro i; fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_succ, min_def, max_def]
