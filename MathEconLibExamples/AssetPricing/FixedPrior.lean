/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.CompressedCall
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A fixed pricing law can force crossing price labels

The robust interval conclusion in `CompressedCall` depends on requiring accuracy
for every pricing distribution. Fix prices 0, 3, 4, 7 with probabilities 1, 1, 2, 2
in sixths. Two labels suffice for uniform call error 4/9, but every contiguous
report has error at least 11/24. Even a single unused label is allowed.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.CompressedCall.FixedPrior
open MathEconLib.Probability Finset

/-- Terminal prices in increasing order. -/
def price (i : Fin 4) : ℝ := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 7

/-- Every state has positive pricing mass. -/
def law : FinDist (Fin 4) :=
  ⟨fun i => if i < 2 then 1/6 else 1/3, by intro i; dsimp only; split <;> norm_num,
    by norm_num [Fin.sum_univ_four]⟩

/-- Undiscounted call underpricing. -/
def loss (r : Fin 4 → Bool) (K : ℝ) := call price law K - compressed price r law K

/-- The two pairs are {0,4} and {3,7} in price units. -/
def crossing (i : Fin 4) : Bool := decide (i = 1 ∨ i = 3)

/-- Isolate the top price. -/
def cut (i : Fin 4) : Bool := decide (i = 3)

/-- Every fiber is an interval in price order. -/
def Contiguous (r : Fin 4 → Bool) : Prop :=
  ∀ i j k, price i ≤ price j → price j ≤ price k → r i = r k → r i = r j

theorem crossing_upper (K : ℝ) : loss crossing K ≤ 4/9 := by
  simp only [loss, call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [price,
    crossing, Fin.sum_univ_four, Fintype.univ_bool, sum_filter]
  simp only [max_def]
  grind

theorem cut_upper (K : ℝ) : loss cut K ≤ 11/24 := by
  simp only [loss, call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [price,
    cut, Fin.sum_univ_four, Fintype.univ_bool, sum_filter]
  simp only [max_def]
  grind

theorem cut_contiguous : Contiguous cut := by
  have top (i : Fin 4) (hi : i ≠ 3) : price i < 7 := by
    unfold price
    split_ifs <;> norm_num
    omega
  have eq : price 3 = 7 := by norm_num [price]
  intro i j k hij hjk he
  simp only [cut, decide_eq_decide] at *
  constructor
  · intro h
    subst i
    by_contra hj
    exact (top j hj).not_ge (eq ▸ hij)
  · intro h
    subst j
    apply he.mpr
    by_contra hk
    exact (top k hk).not_ge (eq ▸ hjk)

set_option maxHeartbeats 2000000 in
-- Checking all sixteen binary assignments requires repeated rational normalization.
/-- The two test strikes separate all nonalternating maps from the optimum. -/
theorem obstruction (r : Fin 4 → Bool) :
    (r 0 = r 2 ∧ r 1 = r 3 ∧ r 0 ≠ r 1 ∧ loss r (8/3) = 4/9) ∨
    11/24 ≤ loss r (11/4) ∨ 11/24 ≤ loss r (11/2) := by
  simp only [loss, call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [price, Fin.sum_univ_four, Fintype.univ_bool, sum_filter, max_def]
  cases a : r 0 <;> cases b : r 1 <;> cases c : r 2 <;> cases d : r 3 <;> norm_num [max_def]

/-- All binary reports whose worst error is below 11/24 must alternate. -/
theorem forced_crossing (r : Fin 4 → Bool) (h : ∀ K, loss r K < 11 / 24) :
    r 0 = r 2 ∧ r 1 = r 3 ∧ r 0 ≠ r 1 := by
  rcases obstruction r with ⟨a, b, c, -⟩ | bad | bad
  · exact ⟨a, b, c⟩
  · exact ((h _).not_ge bad).elim
  · exact ((h _).not_ge bad).elim

/-- Exact minimum across all binary reports. -/
theorem unrestricted :
    IsLeast {e : ℝ | ∃ r, ∀ K, loss r K ≤ e} (4/9) := by
  refine ⟨⟨crossing, crossing_upper⟩, ?_⟩
  rintro e ⟨r, h⟩
  rcases obstruction r with ⟨-, -, -, eq⟩ | bad | bad
  · exact eq.ge.trans (h _)
  · exact le_trans (by norm_num : (4:ℝ)/9 ≤ 11/24) (bad.trans (h _))
  · exact le_trans (by norm_num : (4:ℝ)/9 ≤ 11/24) (bad.trans (h _))

/-- Exact minimum with interval fibers. This exceeds the unrestricted value by 1/72. -/
theorem intervals :
    IsLeast {e : ℝ | ∃ r, Contiguous r ∧ ∀ K, loss r K ≤ e} (11/24) := by
  refine ⟨⟨cut, cut_contiguous, cut_upper⟩, ?_⟩
  rintro e ⟨r, hc, h⟩
  by_contra! he
  obtain ⟨eq, -, ne⟩ := forced_crossing r fun K => (h K).trans_lt he
  exact ne (hc 0 1 2 (by norm_num [price]) (by norm_num [price]) eq)

/-- Both worst losses occur at actual strikes. -/
theorem peaks : loss crossing (8/3) = 4/9 ∧ loss cut (11/4) = 11/24 := by
  simp only [loss, call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [price, crossing, cut, Fin.sum_univ_four, Fintype.univ_bool, sum_filter, max_def]

/-- Every contiguous binary report has a strike at which it loses at least
1/72 more than the crossing report can lose at any strike. -/
theorem interval_penalty (r : Fin 4 → Bool) (hc : Contiguous r) :
    ∃ K, ∀ L, loss crossing L + 1/72 ≤ loss r K := by
  have bad : ∃ K, 11/24 ≤ loss r K := by
    by_contra! h
    obtain ⟨eq, -, ne⟩ := forced_crossing r h
    exact ne (hc 0 1 2 (by norm_num [price]) (by norm_num [price]) eq)
  obtain ⟨K, hK⟩ := bad
  exact ⟨K, fun L => by linarith [crossing_upper L]⟩

end MathEconLib.Examples.CompressedCall.FixedPrior
