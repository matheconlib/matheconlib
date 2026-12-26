/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite mixture stability regression checks

Check public error bounds with different source and target types, identical rows,
uniform resets, and an asymmetric reset with a zero entry.
-/

set_option linter.privateModule false

open BigOperators MathEconLib.Probability

example {S T : Type*} [Fintype S] [Fintype T]
    (μ ν : FinDist S) (P : S → FinDist T) :
    (∑ t, |(FinDist.finMixture μ P).pmf t - (FinDist.finMixture ν P).pmf t|) ≤
      ∑ s, |μ.pmf s - ν.pmf s| :=
  FinDist.sum_abs_finMixture_sub_le μ ν P

example {S T : Type*} [Fintype S] [Fintype T]
    (μ : FinDist S) (P Q : S → FinDist T) :
    (∑ t, |(FinDist.finMixture μ P).pmf t - (FinDist.finMixture μ Q).pmf t|) ≤
      ∑ s, μ.pmf s * (∑ t, |(P s).pmf t - (Q s).pmf t|) :=
  FinDist.sum_abs_finMixture_sub_le_weighted μ P Q

/-- Identical rows erase all initial-law differences in one step. -/
example (μ ν : FinDist Bool) (q : FinDist (Fin 2)) :
    (∑ t, |(FinDist.finMixture μ (fun _ => q)).pmf t -
      (FinDist.finMixture ν (fun _ => q)).pmf t|) = 0 := by
  simp only [FinDist.finMixture_pmf, ← Finset.sum_mul, μ.sum_one, ν.sum_one,
    one_mul, sub_self, abs_zero, Finset.sum_const_zero]

/-- The adapted estimate is available without a new Markov carrier. -/
example {S T : Type*} [Fintype S] [Fintype T]
    (μ ν : FinDist S) (P : S → FinDist T) (ε : ℝ)
    (h : ∀ s t, ε ≤ (P s).pmf t) :
    (∑ t, |(FinDist.finMixture μ P).pmf t - (FinDist.finMixture ν P).pmf t|) ≤
      (1 - Fintype.card T * ε) * (∑ s, |μ.pmf s - ν.pmf s|) :=
  FinDist.sum_abs_finMixture_sub_le_of_uniformLowerBound μ ν P ε h

/-- A two-state process retains its state half the time and otherwise resets uniformly. -/
private noncomputable def resetRow (s : Fin 2) : FinDist (Fin 2) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ FinDist.uniform (FinDist.pure s)

/-- Every initial-law discrepancy contracts by at least a factor of one half. -/
example (μ ν : FinDist (Fin 2)) :
    (∑ t, |(FinDist.finMixture μ resetRow).pmf t -
      (FinDist.finMixture ν resetRow).pmf t|) ≤
      (1 / 2 : ℝ) * (∑ s, |μ.pmf s - ν.pmf s|) := by
  have h (s t : Fin 2) : (1 / 4 : ℝ) ≤ (resetRow s).pmf t := by
    have hu : (FinDist.uniform (α := Fin 2)).pmf t = (1 / 2 : ℝ) := by
      rw [FinDist.uniform_pmf]
      norm_num [Fintype.card_fin]
    rw [resetRow, FinDist.mixture_pmf, hu]
    change (1 / 4 : ℝ) ≤ (1 / 2) * (1 / 2) + (1 - 1 / 2) * (FinDist.pure s).pmf t
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by norm_num) ((FinDist.pure s).nonneg t))
  have hb := FinDist.sum_abs_finMixture_sub_le_of_uniformLowerBound μ ν resetRow (1 / 4) h
  have hc : 1 - (Fintype.card (Fin 2) : ℝ) * (1 / 4) = 1 / 2 := by
    norm_num [Fintype.card_fin]
  rw [hc] at hb
  exact hb

/-- Reset to state zero with probability three quarters, otherwise retain the state. -/
private noncomputable def biasedResetRow (s : Fin 2) : FinDist (Fin 2) :=
  FinDist.mixture ⟨3 / 4, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure s)

/-- A nonuniform lower envelope certifies contraction even when one entry vanishes. -/
example (μ ν : FinDist (Fin 2)) :
    (∑ t, |(FinDist.finMixture μ biasedResetRow).pmf t -
      (FinDist.finMixture ν biasedResetRow).pmf t|) ≤
      (1 / 4 : ℝ) * (∑ s, |μ.pmf s - ν.pmf s|) := by
  let l : Fin 2 → ℝ := fun t => (3 / 4 : ℝ) * (FinDist.pure (0 : Fin 2)).pmf t
  have h (s t : Fin 2) : l t ≤ (biasedResetRow s).pmf t := by
    rw [biasedResetRow, FinDist.mixture_pmf]
    change (3 / 4 : ℝ) * (FinDist.pure (0 : Fin 2)).pmf t ≤
      (3 / 4 : ℝ) * (FinDist.pure (0 : Fin 2)).pmf t +
        (1 - 3 / 4) * (FinDist.pure s).pmf t
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((FinDist.pure s).nonneg t))
  have hs : ∑ t, l t = (3 / 4 : ℝ) := by
    change (∑ t, (3 / 4 : ℝ) * (FinDist.pure (0 : Fin 2)).pmf t) = 3 / 4
    rw [← Finset.mul_sum, (FinDist.pure (0 : Fin 2)).sum_one, mul_one]
  have hb := FinDist.sum_abs_finMixture_sub_le_of_lowerBound μ ν biasedResetRow l h
  have hc : 1 - (∑ t, l t) = (1 / 4 : ℝ) := by
    rw [hs]
    norm_num
  rw [hc] at hb
  exact hb

/-- No strictly positive constant floor exists in this asymmetric example. -/
example : (biasedResetRow 0).pmf 1 = 0 := by
  rw [biasedResetRow, FinDist.mixture_pmf]
  simp only [FinDist.pure_pmf_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]

/-- A worker must switch sectors, choosing each alternative with probability one half. -/
private noncomputable def switchSector (i : Fin 3) : FinDist (Fin 3) :=
  ⟨fun j => if i = j then 0 else 1 / 2, by
    constructor
    · intro j
      change 0 ≤ (if i = j then (0 : ℝ) else 1 / 2)
      split <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_succ]⟩

@[simp] private lemma switchSector_apply (i j : Fin 3) :
    switchSector i j = if i = j then 0 else 1 / 2 := rfl

-- Every pair shares half its mass, although each sector is excluded by one row.
example : FinDist.dobrushin switchSector = 1 / 2 := by
  apply le_antisymm
  · rw [FinDist.dobrushin_le_iff_overlap]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, min_def]
  · have h := (FinDist.dobrushin_le_iff_overlap switchSector _).mp le_rfl 0 1
    norm_num [Fin.sum_univ_succ, min_def] at h
    linarith

example (l : Fin 3 → ℝ) (h : ∀ i j, l j ≤ (switchSector i).pmf j) :
    ∑ j, l j ≤ 0 :=
  Finset.sum_nonpos fun j _ => by simpa using h j j
