/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Trade.Resistance
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed form for a balanced two-region trade table

Domestic sales are endogenous. The ratio of the two domestic kernel entries'
product to the two international entries' product determines bilateral sales in value terms.
The rationalized formula is regular at a unit ratio.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade.AVW

/-- Bilateral sales in value terms in either direction for incomes `y`, `z` and kernel ratio `ρ`. -/
def crossTrade (y z ρ : ℝ) :=
  2*y*z / (y + z + Real.sqrt ((y-z)^2 + 4*ρ*y*z))

theorem crossTrade_eq {x y z ρ : ℝ} (hx : 0 < x) (hy : x < y) (hz : x < z)
    (he : (y - x) * (z - x) = ρ * x ^ 2) : x = crossTrade y z ρ := by
  have hy' := hx.trans hy
  have hz' := hx.trans hz
  have hp : 0 ≤ 2*y*z - (y+z)*x := by
    nlinarith [mul_pos hy' (sub_pos.mpr hz), mul_pos hz' (sub_pos.mpr hy)]
  have hr : 0 ≤ (y-z)^2 + 4*ρ*y*z := by
    have hρ : 0 < ρ := pos_of_mul_pos_left
      (he ▸ mul_pos (sub_pos.mpr hy) (sub_pos.mpr hz) : 0 < ρ*x^2) (sq_nonneg _)
    positivity
  have hs : (x*Real.sqrt ((y-z)^2 + 4*ρ*y*z))^2 = (2*y*z - (y+z)*x)^2 := by
    rw [mul_pow, Real.sq_sqrt hr]
    linear_combination -4*y*z*he
  have heq := (sq_eq_sq₀ (by positivity : 0 ≤ x*Real.sqrt ((y-z)^2 + 4*ρ*y*z)) hp).mp hs
  rw [crossTrade, eq_div_iff (by positivity)]
  linarith

/-- Product of domestic kernel entries divided by the product of cross-border entries. -/
def kernelRatio (K : Bool → Bool → ℝ) :=
  K false false * K true true / (K false true * K true false)

/-- A solution for the entire two-region matrix, without iterative computation.
The economic assumption is that each region's spending equals its income. -/
theorem two_region_formula {X K : Bool → Bool → ℝ} {Y : Bool → ℝ}
    (hx : Gravity X K) (hk : ∀ i j, 0 < K i j) (hm : Margins X Y Y) :
    let x := crossTrade (Y false) (Y true) (kernelRatio K)
    X false true = x ∧ X true false = x ∧
      X false false = Y false - x ∧ X true true = Y true - x := by
  have ht := hx.tetrad false true false true
  have hpos (i j : Bool) : 0 < X i j := by
    obtain ⟨u,v,hu,hv,h⟩ := hx
    rw [h]
    exact mul_pos (mul_pos (hu i) (hv j)) (hk i j)
  have h₀ := hm.1 false
  have h₁ := hm.1 true
  have h₂ := hm.2 false
  simp only [Fintype.sum_bool] at h₀ h₁ h₂
  have hs : X true false = X false true := by linarith
  have ha : Y false - X false true = X false false := by linarith
  have hb : Y true - X false true = X true true := by linarith
  have he : X false true = crossTrade (Y false) (Y true) (kernelRatio K) := by
    apply crossTrade_eq (hpos false true)
    · linarith [hpos false false]
    · linarith [hpos true true]
    · rw [ha, hb, kernelRatio, div_mul_eq_mul_div,
        eq_div_iff (mul_pos (hk false true) (hk true false)).ne']
      rw [hs] at ht
      linear_combination ht
  dsimp only
  rw [← he]
  exact ⟨rfl, hs, ha.symm, hb.symm⟩

end MathEconLib.Examples.Trade.AVW
