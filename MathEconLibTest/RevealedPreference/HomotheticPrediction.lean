/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib.RevealedPreference.WGARP.HomotheticPrediction

/-!
# A three-observation homothetic WGARP prediction

The reciprocal pair products are one. The longer cycle product is one eighth.
Each observed ray fails at unit prices, and the equal mixture gives a prediction.
-/

set_option autoImplicit false
set_option linter.privateModule false

noncomputable section

open MathEconLib.RevealedPreference

example {n : ℕ} {T : Type*} (D : Dataset n T) :
    HomotheticWGARP D ↔ ReciprocalPairs D :=
  homotheticWGARP_iff_reciprocalPairs D

example {n : ℕ} {T : Type*} [Finite T] [NeZero n]
    (D : Dataset n T) (hD : HomotheticWGARP D)
    (p : Bundle n) (hp : ∀ i, 0 < p i) (w : ℝ) (hw : 0 < w) :
    ∃ (x : Bundle n) (hx : Nonnegative x), dot p x = w ∧
      HomotheticWGARP (D.withPurchase p hp x hx) :=
  exists_homotheticWGARP_prediction D hD p hp w hw

#print axioms MathEconLib.RevealedPreference.homotheticWGARP_iff_reciprocalPairs
#print axioms MathEconLib.RevealedPreference.exists_homotheticWGARP_prediction

private def cyclePrice (i : Fin 3) : Bundle 3 :=
  ![![1, 1 / 2, 2], ![2, 1, 1 / 2], ![1 / 2, 2, 1]] i

private def cycleDataset : Dataset 3 (Fin 3) where
  price := cyclePrice
  choice i := Pi.single i 1
  price_pos i j := by
    fin_cases i <;> fin_cases j <;> norm_num [cyclePrice]
  choice_nonneg i j := by
    simp only [Pi.single_apply]
    split <;> norm_num

private theorem cycle_pair_products (i j : Fin 3) :
    expenditure cycleDataset i (cycleDataset.choice i) *
      expenditure cycleDataset j (cycleDataset.choice j) =
    expenditure cycleDataset i (cycleDataset.choice j) *
      expenditure cycleDataset j (cycleDataset.choice i) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct_single]

private theorem cycle_homothetic : HomotheticWGARP cycleDataset :=
  (homotheticWGARP_iff_reciprocalPairs _).mpr fun i j ↦ (cycle_pair_products i j).le

example : ∃ (x : Bundle 3) (hx : Nonnegative x), dot (fun _ ↦ 1) x = 1 ∧
    HomotheticWGARP (cycleDataset.withPurchase (fun _ ↦ 1) (fun _ ↦ zero_lt_one) x hx) :=
  exists_homotheticWGARP_prediction cycleDataset cycle_homothetic
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1 zero_lt_one

example (i : Fin 3) :
    ∃ j, expenditure cycleDataset j (cycleDataset.choice i) <
      expenditure cycleDataset j (cycleDataset.choice j) := by
  fin_cases i
  · use 2
    norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct_single]
  · use 0
    norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct_single]
  · use 1
    norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct_single]

example :
    dot (fun _ : Fin 3 ↦ 1) (fun _ ↦ (1 : ℝ) / 3) = 1 ∧
    ∀ i : Fin 3, expenditure cycleDataset i (fun _ ↦ (1 : ℝ) / 3) = 7 / 6 := by
  constructor
  · norm_num [dot, dotProduct, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct,
      Fin.sum_univ_three]

example :
    expenditure cycleDataset 0 (cycleDataset.choice 1) *
      expenditure cycleDataset 1 (cycleDataset.choice 2) *
      expenditure cycleDataset 2 (cycleDataset.choice 0) = 1 / 8 := by
  norm_num [expenditure, cycleDataset, cyclePrice, dot, dotProduct_single]
