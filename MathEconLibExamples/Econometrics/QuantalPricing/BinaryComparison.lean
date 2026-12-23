/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MergerWelfare
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional odds comparisons for two binary prices -/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

private def state (x y : Bool) : Bool → Bool := fun i ↦ if i then y else x

private lemma update_false (x y z : Bool) :
    Function.update (state x y) false z = state z y := by
  funext i
  cases i <;> simp [state]

private lemma update_true (x y z : Bool) :
    Function.update (state x y) true z = state x z := by
  funext i
  cases i <;> simp [state]

private lemma sum_four (f : (Bool → Bool) → ℝ) :
    ∑ s, f s = f (state false false) + f (state false true) +
      f (state true false) + f (state true true) := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change f (state true true) + f (state true false) +
    (f (state false true) + f (state false false)) = _
  ring

private lemma comparison {p : Bool → Bool → ℝ} {q : (Bool → Bool) → ℝ}
    (hp : ∀ i, Simplex (p i)) (hq : Simplex q) (W : (Bool → Bool) → ℝ)
    (h : ∀ i s t,
      0 < (p i true * q (Function.update s i false) -
        p i false * q (Function.update s i true)) *
        (W (Function.update t i false) - W (Function.update t i true))) :
    (∑ s, (∏ i, p i (s i)) * W s) < average q W := by
  let a := p false false
  let b := p false true
  let c := p true false
  let d := p true true
  let e := q (state false false)
  let f := q (state false true)
  let g := q (state true false)
  let k := q (state true true)
  let E := W (state false false)
  let F := W (state false true)
  let G := W (state true false)
  let H := W (state true true)
  have ha : a = 1 - b := by
    have hh := (hp false).2
    simp only [Fintype.sum_bool] at hh
    dsimp [a, b]; linarith
  have hc : c = 1 - d := by
    have hh := (hp true).2
    simp only [Fintype.sum_bool] at hh
    dsimp [c, d]; linarith
  have he : e = 1 - f - g - k := by
    have hh := hq.2
    rw [sum_four] at hh
    dsimp [e, f, g, k]; linarith
  have h0 : 0 < (b*e-a*g)*(E-G) := by
    simpa only [update_false] using h false (state false false) (state false false)
  have h1 : 0 < (b*f-a*k)*(F-H) := by
    simpa only [update_false] using h false (state false true) (state false true)
  have h2 : 0 < (d*e-c*f+d*g-c*k)*(E-F) := by
    have h20 := h true (state false false) (state false false)
    have h21 := h true (state true false) (state false false)
    simp only [update_true] at h20 h21
    change 0 < (d*e-c*f)*(E-F) at h20
    change 0 < (d*g-c*k)*(E-F) at h21
    nlinarith only [h20, h21]
  have h3 : 0 < (d*e-c*f+d*g-c*k)*(G-H) := by
    have h30 := h true (state false false) (state true false)
    have h31 := h true (state true false) (state true false)
    simp only [update_true] at h30 h31
    change 0 < (d*e-c*f)*(G-H) at h30
    change 0 < (d*g-c*k)*(G-H) at h31
    nlinarith only [h30, h31]
  have h2a := mul_nonneg ((hp false).1 false) h2.le
  have h3b := mul_nonneg ((hp false).1 true) h3.le
  change 0 ≤ a * ((d*e-c*f+d*g-c*k)*(E-F)) at h2a
  change 0 ≤ b * ((d*e-c*f+d*g-c*k)*(G-H)) at h3b
  have hid : e*E+f*F+g*G+k*H - (a*c*E+a*d*F+b*c*G+b*d*H) =
      (b*e-a*g)*(E-G)+(b*f-a*k)*(F-H)+
        a*((d*e-c*f+d*g-c*k)*(E-F))+b*((d*e-c*f+d*g-c*k)*(G-H)) := by
    rw [ha, hc, he]
    ring
  simp only [average, sum_four, Fintype.prod_bool, state, Bool.false_eq_true,
    ↓reduceIte]
  change c*a*E+d*a*F+c*b*G+d*b*H < e*E+f*F+g*G+k*H
  nlinarith only [hid, h0, h1, h2a, h3b]

/-- Strictly lower conditional odds of the high price raise expected consumer welfare. -/
theorem independent_lt_joint {p : Bool → Bool → ℝ} {q : (Bool → Bool) → ℝ}
    (hp : ∀ i, Simplex (p i)) (hq : Simplex q)
    (W : (Bool → Bool) → ℝ)
    (hW : ∀ i s, W (Function.update s i true) < W (Function.update s i false))
    (hodds : ∀ i s, p i false * q (Function.update s i true) <
      q (Function.update s i false) * p i true) :
    (∑ s, (∏ i, p i (s i)) * W s) < average q W := by
  apply comparison hp hq W
  intro i s t
  exact mul_pos (by nlinarith only [hodds i s]) (sub_pos.mpr (hW i t))

/-- Strictly higher conditional odds of the high price lower expected consumer welfare. -/
theorem joint_lt_independent {p : Bool → Bool → ℝ} {q : (Bool → Bool) → ℝ}
    (hp : ∀ i, Simplex (p i)) (hq : Simplex q)
    (W : (Bool → Bool) → ℝ)
    (hW : ∀ i s, W (Function.update s i true) < W (Function.update s i false))
    (hodds : ∀ i s, q (Function.update s i false) * p i true <
      p i false * q (Function.update s i true)) :
    average q W < ∑ s, (∏ i, p i (s i)) * W s := by
  have hh := comparison hp hq (fun s ↦ -W s) (by
    intro i s t
    apply mul_pos_of_neg_of_neg
    · nlinarith only [hodds i s]
    · linarith only [hW i t])
  simp only [average, mul_neg, Finset.sum_neg_distrib] at hh
  unfold average
  linarith only [hh]

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
