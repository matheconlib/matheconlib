/-
Copyright (c) 2026 Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers, Sven Hardy Benson, Bo Cowgill
-/
module

import MathEconLib.Competition.Cournot.Linear
import Mathlib.Tactic

/-! Regression checks for the shared linear Cournot game and restricted actions. -/

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

-- The bounded duopoly parameters of #176: equilibrium quantity 1/3 and profit 1/9.
example : symmetricQuantity 2 2 1 1 = 1 / 3 := by norm_num [symmetricQuantity]

example (i : Fin 2) : profit 2 1 1 i (fun _ => symmetricQuantity 2 2 1 1) = 1 / 9 := by
  norm_num [profit, symmetricQuantity, Fin.sum_univ_two]

-- Restrict to capacity 1 using Nash transport, without another optimization proof.
example : ((game 2 2 1 1).comapActions
    (fun _ (q : Set.Icc (0 : ℝ) 1) => (⟨q.val, q.property.1⟩ : {q : ℝ // 0 ≤ q}))).IsNash
      (fun _ => (⟨1 / 3, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
  apply StrategicGame.IsNash.comapActions
  convert symmetricProfile_isNash 2 2 1 1 (by norm_num) (by norm_num) using 1
  funext i
  apply Subtype.ext
  norm_num [symmetricProfile, symmetricQuantity]

-- Equality of cost and intercept gives the zero profile.
example (n : ℕ) (a b : ℝ) : symmetricQuantity n a b a = 0 := by simp [symmetricQuantity]

-- Auxiliary optimality remains available above the intercept, where quantities are negative.
example : (unconstrainedGame 2 1 1 2).IsNash (fun _ => symmetricQuantity 2 1 1 2) :=
  unconstrained_symmetricProfile_isNash 2 1 1 2 (by norm_num)

-- The scalar identity is retained even for zero firms.
example (a b k x : ℝ) (hb : 0 < b) :
    symmetricQuantity 0 a b k * (a - b * (0 * symmetricQuantity 0 a b k) - k) -
      x * (a - b * (x + (0 - 1) * symmetricQuantity 0 a b k) - k) =
        b * (x - symmetricQuantity 0 a b k) ^ 2 :=
  by simpa only [Nat.cast_zero] using symmetricQuantity_payoff_gap 0 a b k hb x

-- Increasing own output changes price: the deviator earns 0 (rather than 2/9).
example : profit 2 1 1 (0 : Fin 2) (Function.update (fun _ => (1 / 3 : ℝ)) 0 (2 / 3)) = 0 := by
  norm_num [profit, Fin.sum_univ_two]

-- The actual nonnegative-quantity Nash profiles before and after a two-firm merger.
-- At a = 12, b = 1, k = 0, the insiders' total profit falls from 18 to 16.
example :
    (game 3 12 1 0).IsNash (symmetricProfile 3 12 1 0 (by norm_num) (by norm_num)) ∧
    (game 2 12 1 0).IsNash (symmetricProfile 2 12 1 0 (by norm_num) (by norm_num)) ∧
    profit 12 1 0 (0 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) <
      profit 12 1 0 (0 : Fin 3) (fun _ => symmetricQuantity 3 12 1 0) +
      profit 12 1 0 (1 : Fin 3) (fun _ => symmetricQuantity 3 12 1 0) :=
  ⟨symmetricProfile_isNash 3 12 1 0 (by norm_num) (by norm_num),
    symmetricProfile_isNash 2 12 1 0 (by norm_num) (by norm_num),
    symmetric_two_firm_merger_loss 0 12 1 0 (by norm_num) (by norm_num) 0 0 1⟩

example (i : Fin 3) :
    profit 12 1 0 i (fun _ => symmetricQuantity 3 12 1 0) = 9 := by
  rw [symmetric_profit_eq 12 1 0 (by norm_num)]
  norm_num

example (i : Fin 2) :
    profit 12 1 0 i (fun _ => symmetricQuantity 2 12 1 0) = 16 := by
  rw [symmetric_profit_eq 12 1 0 (by norm_num)]
  norm_num

-- The nonmerging firm's gain is a distinct prediction of the same model:
-- its individual profit rises from 9 to 16 when its two rivals merge.
-- The two markets use different index types; the indices identify the outsider
-- in each respective market, not a transport of firm identities.
example : profit 12 1 0 (2 : Fin 3) (fun _ => symmetricQuantity 3 12 1 0) <
    profit 12 1 0 (1 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) := by
  simp only [symmetric_profit_eq 12 1 0 (by norm_num)]
  norm_num

-- Boundary: merging a duopoly into a monopoly is profitable (36 > 32).
example :
    profit 12 1 0 (0 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) +
      profit 12 1 0 (1 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) <
    profit 12 1 0 (0 : Fin 1) (fun _ => symmetricQuantity 1 12 1 0) := by
  simp only [symmetric_profit_eq 12 1 0 (by norm_num)]
  norm_num

-- At cost equal to the intercept, strict loss is impossible.
example (n : ℕ) (a b : ℝ) (hb : 0 < b) (i : Fin n) :
    profit a b a i (fun _ => symmetricQuantity n a b a) = 0 := by
  rw [symmetric_profit_eq a b a hb]
  simp

-- Three participants and one outsider: 75% of firms merge, but no strict gain.
example : ¬ ((∑ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      profit 12 1 0 i (fun _ => symmetricQuantity 4 12 1 0)) <
    profit 12 1 0 (0 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0)) := by
  intro h
  have hcount := (symmetric_merger_profitable_iff 1 3 (by decide) 12 1 0
     (by norm_num) (by norm_num) {0, 1, 2} (by decide) 0).mp h
  norm_num at hcount

-- Four participants and one outsider: exactly 80%, with equality rather than profit.
example : profit 12 1 0 (0 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) =
    ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)),
      profit 12 1 0 i (fun _ => symmetricQuantity 5 12 1 0) :=
  (symmetric_merger_break_even_iff 1 4 (by decide) 12 1 0
     (by norm_num) (by norm_num) {0, 1, 2, 3} (by decide) 0).2 (by decide)

-- Nine of eleven firms merge. The insiders break even, while both outsiders gain.
example :
    profit 12 1 0 (0 : Fin 3) (fun _ => symmetricQuantity 3 12 1 0) =
      ∑ i ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 11)),
        profit 12 1 0 i (fun _ => symmetricQuantity 11 12 1 0) :=
  (symmetric_merger_break_even_iff 2 9 (by decide) 12 1 0
    (by norm_num) (by norm_num) {0, 1, 2, 3, 4, 5, 6, 7, 8} (by decide) 0).2 (by decide)

example (i : Fin 11) (j : Fin 3) :
    profit 12 1 0 i (fun _ => symmetricQuantity 11 12 1 0) = 1 ∧
    profit 12 1 0 j (fun _ => symmetricQuantity 3 12 1 0) = 9 := by
  simp only [symmetric_profit_eq 12 1 0 (by norm_num)]
  norm_num

-- Five participants and one outsider: strict gain, with explicit Nash witnesses.
example :
    (game 6 12 1 0).IsNash (symmetricProfile 6 12 1 0 (by norm_num) (by norm_num)) ∧
    (game 2 12 1 0).IsNash (symmetricProfile 2 12 1 0 (by norm_num) (by norm_num)) ∧
    (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      profit 12 1 0 i (fun _ => symmetricQuantity 6 12 1 0)) <
      profit 12 1 0 (0 : Fin 2) (fun _ => symmetricQuantity 2 12 1 0) :=
  ⟨symmetricProfile_isNash 6 12 1 0 (by norm_num) (by norm_num),
    symmetricProfile_isNash 2 12 1 0 (by norm_num) (by norm_num),
    (symmetric_merger_profitable_iff 1 5 (by decide) 12 1 0
       (by norm_num) (by norm_num) {0, 1, 2, 3, 4} (by decide) 0).2
      (by decide)⟩

-- Production shuts down when the demand intercept is at or below marginal cost.
example (i : Fin 6) :
    (symmetricNashProfile 6 0 1 1 (by norm_num) i).val = 0 ∧
    (symmetricNashProfile 6 1 1 1 (by norm_num) i).val = 0 := by
  norm_num [symmetricNashProfile_val, max_def]

-- Five participants clear the size cutoff, but a merger at shutdown gives no strict gain.
example :
    (game 6 0 1 1).IsNash (symmetricNashProfile 6 0 1 1 (by norm_num)) ∧
    (game 2 0 1 1).IsNash (symmetricNashProfile 2 0 1 1 (by norm_num)) ∧
    ¬ ((∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (game 6 0 1 1).payoff i (symmetricNashProfile 6 0 1 1 (by norm_num))) <
        (game 2 0 1 1).payoff 0 (symmetricNashProfile 2 0 1 1 (by norm_num))) := by
  refine ⟨symmetricNashProfile_isNash 6 0 1 1 (by norm_num),
    symmetricNashProfile_isNash 2 0 1 1 (by norm_num), ?_⟩
  rw [symmetricNashProfile_merger_profitable_iff 1 5 (by decide) 0 1 1
    (by norm_num) {0, 1, 2, 3, 4} (by decide) 0]
  norm_num

-- The same coalition size with positive demand margin yields a strict gain.
example :
    (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (game 6 12 1 0).payoff i (symmetricNashProfile 6 12 1 0 (by norm_num))) <
      (game 2 12 1 0).payoff 0 (symmetricNashProfile 2 12 1 0 (by norm_num)) :=
  (symmetricNashProfile_merger_profitable_iff 1 5 (by decide) 12 1 0
    (by norm_num) {0, 1, 2, 3, 4} (by decide) 0).2 ⟨by norm_num, by decide⟩

#print axioms symmetric_merger_profit_gap
#print axioms symmetric_merger_profitable_iff
#print axioms symmetric_merger_break_even_iff
#print axioms symmetricNashProfile_merger_profitable_iff

#print axioms symmetric_profit_eq
#print axioms symmetric_two_firm_merger_loss

#print axioms symmetric_payoff_gap
#print axioms unconstrained_symmetricProfile_isNash
#print axioms symmetricProfile_isNash
#print axioms zeroProfile_isNash
#print axioms symmetricNashProfile_isNash
