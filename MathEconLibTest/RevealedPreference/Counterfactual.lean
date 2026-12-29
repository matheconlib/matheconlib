/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.RevealedPreference.WGARP.Counterfactual

/-!
# Positive-price WGARP purchases

The same old purchase and candidate pass when both budget comparisons tie.
Changing only the new prices to make the old purchase strictly affordable
requires a strict comparison in the old budget.
-/

set_option linter.privateModule false

open MathEconLib.RevealedPreference

example {n : ℕ} {T : Type*} (D : Dataset n T) (p : Bundle n) (hp : ∀ i, 0 < p i)
    (x : Bundle n) (hx : Nonnegative x) : Dataset n (Option T) :=
  D.withPurchase p hp x hx

example {n : ℕ} {T : Type*} (D : Dataset n T) (hD : WGARP D)
    (p : Bundle n) (hp : ∀ i, 0 < p i) (x : Bundle n) (hx : Nonnegative x) :
    WGARP (D.withPurchase p hp x hx) ↔
      ∀ t, dot p (D.choice t) ≤ dot p x →
        expenditure D t (D.choice t) ≤ expenditure D t x ∧
          (dot p (D.choice t) < dot p x →
            expenditure D t (D.choice t) < expenditure D t x) :=
  wgarp_withPurchase_iff D hD p hp x hx

example {n : ℕ} {T : Type*} (D : Dataset n T) (x : Bundle n) (hx : Nonnegative x) :
    D.withUnitPurchase x hx = D.withPurchase 1 (fun _ ↦ zero_lt_one) x hx :=
  rfl

#print axioms MathEconLib.RevealedPreference.wgarp_withPurchase_iff

private def history : Dataset 2 PUnit where
  price _ := 1
  choice _ := ![1, 0]
  price_pos _ _ := zero_lt_one
  choice_nonneg := by
    intro _ i
    fin_cases i <;> norm_num

private def candidate : Bundle 2 := ![0, 1]

private theorem candidate_nonneg : Nonnegative candidate := by
  intro i
  fin_cases i <;> norm_num [candidate]

example : WGARP (history.withPurchase 1 (fun _ ↦ zero_lt_one) candidate candidate_nonneg) := by
  rw [wgarp_withPurchase_iff history (wgarp_of_subsingleton history)]
  intro t
  norm_num [history, candidate, expenditure, dotProduct, Fin.sum_univ_two]

private theorem price_pos : ∀ i : Fin 2, 0 < (![1, 2] : Bundle 2) i := by
  intro i
  fin_cases i <;> norm_num

example : ¬ WGARP (history.withPurchase ![1, 2] price_pos candidate candidate_nonneg) := by
  rw [wgarp_withPurchase_iff history (wgarp_of_subsingleton history)]
  intro H
  have tests := H PUnit.unit
  norm_num [history, candidate, expenditure, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail] at tests
