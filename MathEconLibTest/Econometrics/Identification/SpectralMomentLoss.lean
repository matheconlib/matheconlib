/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Sharp spectral loss controls

The two spectral records have equal mass and equal first and second moments.
The three-normal realization also matches all one- and two-projection products
and all proper-subset best-fit losses, with distinct full losses.
-/

set_option linter.privateModule false

open MathEconLib.Identification
open scoped BigOperators Matrix

private noncomputable def testSpectrum : Fin 4 → ℝ := ![0, 1/2, 1, 3/2]
private noncomputable def energyPlus : Fin 4 → ℝ := ![0, 3/4, 0, 1/4]
private noncomputable def energyMinus : Fin 4 → ℝ := ![1/4, 0, 3/4, 0]

private theorem spectral_record :
    spectralMass energyPlus = 1 ∧ spectralMass energyMinus = 1 ∧
      spectralMoment testSpectrum energyPlus 1 = 3/4 ∧
      spectralMoment testSpectrum energyMinus 1 = 3/4 ∧
      spectralMoment testSpectrum energyPlus 2 = 3/4 ∧
      spectralMoment testSpectrum energyMinus 2 = 3/4 ∧
      spectralLoss testSpectrum energyPlus = 1 ∧ spectralLoss testSpectrum energyMinus = 3/4 := by
  norm_num [spectralMass, spectralMoment, spectralLoss, testSpectrum, energyPlus, energyMinus,
    Fin.sum_univ_succ]

example : |spectralLoss testSpectrum energyPlus - spectralLoss testSpectrum energyMinus|
    = spectralMass energyPlus / 4 := by
  obtain ⟨hmP, hmN, h₁P, h₁N, h₂P, h₂N, hFP, hFN⟩ := spectral_record
  have h := same_quadratic_moments_loss_gap_le testSpectrum energyPlus energyMinus
    (by intro i; fin_cases i <;> norm_num [energyPlus])
    (by intro i; fin_cases i <;> norm_num [energyMinus])
    (by intro i; fin_cases i <;> norm_num [testSpectrum])
    (hmP.trans hmN.symm) (h₁P.trans h₁N.symm) (h₂P.trans h₂N.symm)
  refine le_antisymm h ?_
  rw [hmP, hFP, hFN]
  norm_num

private noncomputable def a : ℝ := Real.sqrt (1/8)
private noncomputable def t : ℝ := Real.sqrt (3/8)
private noncomputable def b : ℝ := 4*a*t

private theorem a_sq : a^2 = 1/8 := Real.sq_sqrt (by norm_num)
private theorem t_sq : t^2 = 3/8 := Real.sq_sqrt (by norm_num)
private theorem b_sq : b^2 = 3/4 := by
  calc
    b^2 = 16*a^2*t^2 := by unfold b; ring
    _ = 3/4 := by rw [a_sq, t_sq]; norm_num

private noncomputable def U (i : Fin 3) : Fin 4 → ℝ :=
  ![(![1, 0, 0, 0] : Fin 4 → ℝ), ![-a, b, -a, 0], ![0, 0, 1, 0]] i

private noncomputable def y (s : Bool) : Fin 4 → ℝ :=
  if s then ![t, 1/2, t, 0] else ![t, 0, -t, 1/2]

private noncomputable def gram (i j : Fin 3) : ℝ :=
  if i = j then 1 else if i = 1 ∨ j = 1 then -a else 0

private noncomputable def obs (s : Bool) (i : Fin 3) : ℝ :=
  if i = 0 then t else if i = 2 then (if s then t else -t) else 0

private theorem gram_eq (i j : Fin 3) : U i ⬝ᵥ U j = gram i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [U, gram, dotProduct, Fin.sum_univ_succ]
  nlinarith [a_sq, b_sq]

private theorem obs_eq (s : Bool) (i : Fin 3) : U i ⬝ᵥ y s = obs s i := by
  cases s <;> fin_cases i <;>
    norm_num [U, y, obs, b, dotProduct, Fin.sum_univ_succ]
  ring

private theorem y_norm (s : Bool) : y s ⬝ᵥ y s = 1 := by
  cases s <;> norm_num [y, dotProduct, Fin.sum_univ_succ] <;> nlinarith [t_sq]

-- First and second ordered projection products on actual unit normals.
private theorem one_moment (i : Fin 3) :
    obs true i ^ 2 = obs false i ^ 2 := by
  fin_cases i <;> norm_num [obs]

private theorem two_moment (i j : Fin 3) :
    obs true i * gram i j * obs true j =
      obs false i * gram i j * obs false j := by
  fin_cases i <;> fin_cases j <;> norm_num [obs, gram]

private noncomputable def coeff (S : Finset (Fin 3)) (s : Bool) (i : Fin 3) : ℝ :=
  if 0 ∈ S then
    if 1 ∈ S then
      if 2 ∈ S then
        (if s then ![4*t/3, 8*a*t/3, 4*t/3] else ![t, 0, -t]) i
      else ![8*t/7, 8*a*t/7, 0] i
    else if 2 ∈ S then ![t, 0, if s then t else -t] i else ![t, 0, 0] i
  else if 2 ∈ S then
    if 1 ∈ S then ![0, if s then 8*a*t/7 else -8*a*t/7,
      if s then 8*t/7 else -8*t/7] i
    else ![0, 0, if s then t else -t] i
  else 0

private noncomputable def loss (S : Finset (Fin 3)) (s : Bool) : ℝ :=
  if 0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S then (if s then 1 else 3/4)
  else if 0 ∈ S ∧ 2 ∈ S then 3/4
  else if 1 ∈ S ∧ (0 ∈ S ∨ 2 ∈ S) then 3/7
  else if 0 ∈ S ∨ 2 ∈ S then 3/8
  else 0

private theorem masked_sum (S : Finset (Fin 3)) (f : Fin 3 → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem gram_fit (S : Finset (Fin 3)) (s : Bool) (i : Fin 3) (hi : i ∈ S) :
    ∑ j ∈ S, coeff S s j * (U i ⬝ᵥ U j) = U i ⬝ᵥ y s := by
  simp only [gram_eq, obs_eq]
  rw [masked_sum]
  simp only [Fin.sum_univ_succ]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> cases s <;> fin_cases i <;>
    simp [coeff, gram, obs, h0, h1, h2] at hi ⊢ <;>
    ring_nf <;> norm_num [a_sq, t_sq] <;> ring

private theorem loss_eq (S : Finset (Fin 3)) (s : Bool) :
    ∑ i ∈ S, coeff S s i * (U i ⬝ᵥ y s) = loss S s := by
  simp only [obs_eq]
  rw [masked_sum]
  simp only [Fin.sum_univ_succ]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> cases s <;>
    simp [coeff, obs, loss, h0, h1, h2] <;>
    ring_nf <;> norm_num [a_sq, t_sq]

private def Attains (S : Finset (Fin 3)) (s : Bool) (F : ℝ) : Prop :=
  ∃ z : Fin 4 → ℝ, (∀ i ∈ S, U i ⬝ᵥ z = 0) ∧
    (y s - z) ⬝ᵥ (y s - z) = F ∧
    ∀ x : Fin 4 → ℝ, (∀ i ∈ S, U i ⬝ᵥ x = 0) →
      (y s - z) ⬝ᵥ (y s - z) ≤ (y s - x) ⬝ᵥ (y s - x)

private theorem attained (S : Finset (Fin 3)) (s : Bool) : Attains S s (loss S s) := by
  unfold Attains
  rw [← loss_eq]
  exact exists_min_refit_of_gram U S (y s) (coeff S s) (gram_fit S s)

private theorem proper_same (S : Finset (Fin 3)) (h : S ≠ Finset.univ) :
    loss S true = loss S false := by
  have hn : ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
    rintro ⟨h0, h1, h2⟩
    apply h
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  simp [loss, hn]

example :
    y true ⬝ᵥ y true = 1 ∧ y false ⬝ᵥ y false = 1 ∧
    (∀ i : Fin 3, U i ⬝ᵥ U i = 1) ∧
    (∀ i : Fin 3, (U i ⬝ᵥ y true)^2 = (U i ⬝ᵥ y false)^2) ∧
    (∀ i j : Fin 3, (U i ⬝ᵥ y true) * (U i ⬝ᵥ U j) * (U j ⬝ᵥ y true) =
      (U i ⬝ᵥ y false) * (U i ⬝ᵥ U j) * (U j ⬝ᵥ y false)) ∧
    (∀ S : Finset (Fin 3), S ≠ Finset.univ → ∃ F, Attains S true F ∧ Attains S false F) ∧
    Attains Finset.univ true 1 ∧ Attains Finset.univ false (3/4) := by
  refine ⟨y_norm true, y_norm false, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [gram_eq]
    simp [gram]
  · intro i
    simpa only [obs_eq] using one_moment i
  · intro i j
    simpa only [obs_eq, gram_eq] using two_moment i j
  · intro S h
    exact ⟨loss S true, attained S true, by rw [proper_same S h]; exact attained S false⟩
  · simpa [loss] using attained (Finset.univ : Finset (Fin 3)) true
  · simpa [loss] using attained (Finset.univ : Finset (Fin 3)) false
