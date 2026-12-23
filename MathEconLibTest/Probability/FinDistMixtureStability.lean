/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Sharp mixture stability through the public import

The two employment rows give a tight bound for every initial employment-share gap.
The expectation bounds also apply when the row and outcome types differ.
-/

set_option linter.privateModule false

namespace MathEconLib.Probability.FinDist
open scoped BigOperators
private noncomputable def employmentRows (b : Bool) : FinDist Bool :=
  mixture (if b then ⟨9 / 10, by norm_num⟩ else ⟨2 / 5, by norm_num⟩) (pure true) (pure false)

private lemma employmentRows_pmf (b t : Bool) : (employmentRows b).pmf t =
    if t then (if b then (9 / 10 : ℝ) else 2 / 5) else (if b then 1 / 10 else 3 / 5) := by
  cases b <;> cases t <;>
    simp only [employmentRows, mixture_pmf, pure_pmf] <;> norm_num

/-- The transition with employment probabilities 9/10 and 2/5 has exact coefficient 1/2. -/
example : IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : FinDist Bool,
    (∑ t, |(finMixture μ employmentRows).pmf t - (finMixture ν employmentRows).pmf t|) ≤
      C * ∑ i, |μ.pmf i - ν.pmf i|} (1 / 2) := by
  have h := isLeast_finMixture_lipschitz_rowDiameter employmentRows
  have hhalf : dobrushin employmentRows = 1 / 2 := by
    apply le_antisymm
    · apply h.2
      refine ⟨by norm_num, (sum_abs_finMixture_sub_le_iff_row_pair_bound employmentRows
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr ?_⟩
      intro i j
      cases i <;> cases j <;>
        (simp only [Fintype.sum_bool, employmentRows_pmf]; norm_num)
    · have hp := (sum_abs_finMixture_sub_le_iff_row_pair_bound employmentRows h.1.1).mp
        h.1.2 true false
      simp only [Fintype.sum_bool, employmentRows_pmf] at hp
      norm_num at hp
      linarith
  rwa [hhalf] at h

/-- Every initial employment-share gap halves in one period. -/
example (μ ν : FinDist Bool) :
    (finMixture μ employmentRows).pmf true - (finMixture ν employmentRows).pmf true =
      (μ.pmf true - ν.pmf true) / 2 := by
  have mass (p : FinDist Bool) : p.pmf true + p.pmf false = 1 := by
    simpa only [Fintype.sum_bool] using p.sum_one
  simp only [finMixture_pmf, Fintype.sum_bool, employmentRows_pmf, ite_true, ite_false,
    Bool.false_eq_true]
  linarith [mass μ, mass ν]

example (P : Unit → FinDist Bool) : dobrushin P = 0 :=
  dobrushin_eq_zero_of_subsingleton P

example {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] (P : S → FinDist T) (c : ℝ) :
    dobrushin P ≤ c ↔ ∀ i j, (∑ t, |(P i).pmf t - (P j).pmf t|) ≤ 2 * c :=
  dobrushin_le_iff_row_pair_bound P c

example {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] (P : S → FinDist T) :
    dobrushin P = (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
      (fun ij ↦ tv (P ij.1) (P ij.2)) :=
  dobrushin_eq_sup'_tv P

example {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] [DecidableEq S]
    (P : S → FinDist T) :
    ∃ i j : S, (∑ t, |(P i).pmf t - (P j).pmf t|) = 2 * dobrushin P ∧
      (∑ t, |(finMixture (pure i) P).pmf t - (finMixture (pure j) P).pmf t|) =
        dobrushin P * ∑ s, |(pure i).pmf s - (pure j).pmf s| :=
  exists_pure_finMixture_eq_dobrushin P

example {T : Type*} [Fintype T] (p q : FinDist T) (f : T → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : |p.expect f - q.expect f| ≤ p.tv q * d :=
  abs_expect_sub_le_tv_mul_of_span_le p q f h

example {T : Type*} [Fintype T] (p q : FinDist T) (f : T → ℝ) :
    |p.expect f - q.expect f| ≤ p.tv q * Metric.diam (Set.range f) :=
  abs_expect_sub_expect_le_mul_diam p q f

example {S T : Type*} [Fintype S] [Fintype T] [Nonempty S] (P : S → FinDist T) (f : T → ℝ) :
    Metric.diam (Set.range fun i ↦ (P i).expect f) ≤ dobrushin P * Metric.diam (Set.range f) :=
  diam_range_expect_le_dobrushin_mul_diam P f

/-- A three-row employment model with two outcomes contracts payoff spread. -/
example (f : Bool → ℝ) :
    let P (i : Fin 3) := employmentRows (decide (i = 0))
    Metric.diam (Set.range fun i ↦ (P i).expect f) ≤ dobrushin P * Metric.diam (Set.range f) :=
  diam_range_expect_le_dobrushin_mul_diam _ f

end MathEconLib.Probability.FinDist
