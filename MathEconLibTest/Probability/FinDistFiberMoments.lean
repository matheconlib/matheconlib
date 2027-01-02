/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Probability.FinDist.FiberMoments

/-!
# Coarsening occupational data with finite-distribution fiber moments

The normalized between-occupation variance drops strictly if a pooled label hides two
occupied jobs with different group shares. An empty job with a different share does
not suffice. The examples also test the identity schedule and sharpness for arbitrary
wage pairs on two equally weighted records.
-/

open MathEconLib.Probability

variable {J K : Type*} [Fintype J] (μ : FinDist J) [Fintype K] [DecidableEq K]
  (c : J → K) (p : J → ℝ)

example (hr : 0 < μ.expect p) (hu : μ.expect p < 1)
    {i j : J} (hi : 0 < μ.pmf i) (hj : 0 < μ.pmf j) (hc : c i = c j) (hne : p i ≠ p j) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    ((μ.map c).expect (fun k ↦ P k ^ 2) - r ^ 2) / (r * (1 - r)) <
      (μ.expect (fun j ↦ p j ^ 2) - r ^ 2) / (r * (1 - r)) := by
  intro r P
  apply div_lt_div_of_pos_right _ (mul_pos hr (sub_pos.mpr hu))
  apply sub_lt_sub_right
  exact lt_of_le_of_ne (μ.expect_sq_fiberMean_le c p)
    (fun h ↦ hne ((μ.expect_sq_fiberMean_eq_iff c p).mp h i j hi hj hc))

example (s : Bool → ℝ) :
    let d := FinDist.pure true
    let f := fun _ : Bool ↦ false
    (d.map f).expect (fun k ↦ ((d.conditionalOnOrSelf {j | f j = k}).expect s) ^ 2) =
      d.expect (fun j ↦ s j ^ 2) := by
  intro d f
  apply (d.expect_sq_fiberMean_eq_iff f s).mpr
  intro i j hi hj _
  cases i <;> cases j <;> simp_all [d]

-- Changing a source-null label is invisible under the pooled source law.
-- Under another population's label weights, the same change need not vanish.
example (ν : FinDist K) (k₀ : K) (h : (μ.map c).pmf k₀ = 0) (δ : ℝ) :
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    let shift := fun k ↦ if k = k₀ then δ else 0
    (μ.map c).expect (P + shift) = μ.expect p ∧
      ν.expect (P + shift) - ν.expect P = ν.pmf k₀ * δ := by
  intro P shift
  have changeMean (d : FinDist K) : d.expect shift = d.pmf k₀ * δ := by
    simp [shift, FinDist.expect_eq_sum, smul_eq_mul]
  have mean : (μ.map c).expect P = μ.expect p := μ.expect_fiberMean c p
  rw [FinDist.expect_add, mean, changeMean, h, zero_mul, add_zero,
    FinDist.expect_add, changeMean, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

example (hr : 0 < μ.expect p) (hu : μ.expect p < 1) :
    let r := μ.expect p
    let P := fun k ↦ (μ.conditionalOnOrSelf {j | c j = k}).expect p
    (μ.expect (fun j ↦ p j ^ 2) / r -
      μ.expect (fun j ↦ (1 - p j) * p j) / (1 - r)) -
      ((μ.map c).expect (fun k ↦ P k ^ 2) / r -
        (μ.map c).expect (fun k ↦ (1 - P k) * P k) / (1 - r)) =
      μ.expect (fun j ↦ (p j - P (c j)) ^ 2) / (r * (1 - r)) := by
  simpa only [sq] using μ.groupMeanGap_sub_fiberMean c p p hr hu

-- Two equally weighted records pooled into one cell. Wages (0, 2) and (2, 0)
-- give the two signs of the same sharp error. In fact every wage pair works.
example (w : Fin 2 → ℝ) :
    let d : FinDist (Fin 2) := FinDist.uniform
    let b := fun _ : Fin 2 ↦ ()
    let s := fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1
    let S := fun k ↦ (d.conditionalOnOrSelf {j | b j = k}).expect s
    let W := fun k ↦ (d.conditionalOnOrSelf {j | b j = k}).expect w
    let r := d.expect s
    let fine := d.expect (fun j ↦ s j * w j) / r -
      d.expect (fun j ↦ (1 - s j) * w j) / (1 - r)
    let pooled := (d.map b).expect (fun k ↦ S k * W k) / r -
      (d.map b).expect (fun k ↦ (1 - S k) * W k) / (1 - r)
    r = 1 / 2 ∧ fine = w 1 - w 0 ∧ pooled = 0 ∧
      (fine - pooled) ^ 2 =
        ((d.expect (fun j ↦ s j ^ 2) - (d.map b).expect (fun k ↦ S k ^ 2)) *
          (d.expect (fun j ↦ w j ^ 2) - (d.map b).expect (fun k ↦ W k ^ 2))) /
          (r * (1 - r)) ^ 2 := by
  intro d b s S W r fine pooled
  have mean (f : Fin 2 → ℝ) :
      (d.conditionalOnOrSelf {j | b j = ()}).expect f = (f 0 + f 1) / 2 := by
    have e := d.expect_fiberMean b f
    rw [FinDist.expect_map, Function.comp_def] at e
    change d.expect (fun _ ↦ (d.conditionalOnOrSelf {j | b j = ()}).expect f) = _ at e
    rw [FinDist.expect_const] at e
    rw [e]
    norm_num [d, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ]
    ring
  have hr : r = 1 / 2 := by
    norm_num [r, d, s, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ]
  refine ⟨hr, ?_, ?_, ?_⟩
  · unfold fine
    rw [hr]
    norm_num [d, s, FinDist.expect_eq_sum, FinDist.uniform_pmf, Fin.sum_univ_succ]
  · have hs (k : Unit) : S k = 1 / 2 := by
      cases k
      change (d.conditionalOnOrSelf {j | b j = ()}).expect s = _
      rw [mean s]
      norm_num [s]
    simp only [pooled, hr, hs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  · apply (d.groupMeanGap_sub_fiberMean_sq_eq_iff b s w
      (show 0 < r by rw [hr]; norm_num) (show r < 1 by rw [hr]; norm_num)).mpr
    right
    refine ⟨w 1 - w 0, ?_⟩
    intro j _
    change w j - (d.conditionalOnOrSelf {j | b j = ()}).expect w =
      (w 1 - w 0) * (s j - (d.conditionalOnOrSelf {j | b j = ()}).expect s)
    rw [mean, mean]
    fin_cases j <;> norm_num [s] <;> ring
