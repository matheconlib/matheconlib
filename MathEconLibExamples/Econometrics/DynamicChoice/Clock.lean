/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-time decision clocks

An exponential opportunity clock of rate `rate` and continuous discount rate `ρ`
give separate weights for continuation at the next opportunity and a constant
flow until that opportunity. These formulas assume the opportunity clock has
the stated exponential density and survival function. Independence from the
state transition is a separate premise of any factorized transition kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace MathEconLib.Examples.Econometrics.DynamicChoice.Clock

/-- Discounted continuation at an exponentially distributed opportunity time. -/
def exponentialContinuation (rate ρ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (rate * Real.exp (-rate * t))

/-- Discounted constant-flow weight, integrating the exponential survival function. -/
def exponentialFlow (rate ρ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * Real.exp (-rate * t)

private theorem discount_mul_survival (rate ρ t : ℝ) :
    Real.exp (-ρ * t) * Real.exp (-rate * t) = Real.exp (-(rate + ρ) * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The survival-weighted discount function is integrable. -/
theorem exponentialFlow_integrable {rate ρ : ℝ} (h : 0 < rate + ρ) :
    IntegrableOn (fun t : ℝ => Real.exp (-ρ * t) * Real.exp (-rate * t)) (Ioi 0) := by
  simp_rw [discount_mul_survival]
  exact integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0

/-- Integrating discounted survival gives the constant-flow weight. -/
theorem exponentialFlow_eq {rate ρ : ℝ} (h : 0 < rate + ρ) :
    exponentialFlow rate ρ = 1 / (rate + ρ) := by
  unfold exponentialFlow
  simp_rw [discount_mul_survival]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- The discounted exponential density is integrable. -/
theorem exponentialContinuation_integrable {rate ρ : ℝ} (h : 0 < rate + ρ) :
    IntegrableOn (fun t : ℝ => Real.exp (-ρ * t) * (rate * Real.exp (-rate * t)))
      (Ioi 0) := by
  have heq : (fun t : ℝ => Real.exp (-ρ * t) * (rate * Real.exp (-rate * t))) =
      (fun t : ℝ => rate * (Real.exp (-ρ * t) * Real.exp (-rate * t))) := by
    funext t
    ring
  rw [heq]
  exact (exponentialFlow_integrable h).const_mul rate

/-- Integrating the discounted exponential density gives the continuation weight. -/
theorem exponentialContinuation_eq {rate ρ : ℝ} (h : 0 < rate + ρ) :
    exponentialContinuation rate ρ = rate / (rate + ρ) := by
  unfold exponentialContinuation
  have heq : (fun t : ℝ => Real.exp (-ρ * t) * (rate * Real.exp (-rate * t))) =
      (fun t : ℝ => rate * (Real.exp (-ρ * t) * Real.exp (-rate * t))) := by
    funext t
    ring
  rw [heq, integral_const_mul]
  change rate * exponentialFlow rate ρ = _
  rw [exponentialFlow_eq h]
  ring

theorem exponentialFlow_pos {rate ρ : ℝ} (h : 0 < rate + ρ) :
    0 < exponentialFlow rate ρ := by
  rw [exponentialFlow_eq h]
  exact one_div_pos.mpr h

theorem exponentialContinuation_pos {rate ρ : ℝ} (hrate : 0 < rate) (hρ : 0 < ρ) :
    0 < exponentialContinuation rate ρ := by
  rw [exponentialContinuation_eq (add_pos hrate hρ)]
  exact div_pos hrate (add_pos hrate hρ)

theorem exponentialContinuation_lt_one {rate ρ : ℝ} (hrate : 0 < rate) (hρ : 0 < ρ) :
    exponentialContinuation rate ρ < 1 := by
  rw [exponentialContinuation_eq (add_pos hrate hρ)]
  exact (div_lt_one (add_pos hrate hρ)).mpr (lt_add_of_pos_right rate hρ)

/-- Discounted continuation at a specified deterministic delay. -/
def deterministicDiscount (ρ Δ : ℝ) : ℝ := Real.exp (-ρ * Δ)

theorem deterministicDiscount_pos (ρ Δ : ℝ) : 0 < deterministicDiscount ρ Δ :=
  Real.exp_pos _

theorem deterministicDiscount_lt_one {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) :
    deterministicDiscount ρ Δ < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hρ) hΔ

theorem deterministicDiscount_unit (ρ : ℝ) :
    deterministicDiscount ρ 1 = Real.exp (-ρ) := by
  simp [deterministicDiscount]

/-- Discounted flow until a specified nonnegative deterministic delay. -/
def deterministicFlow (ρ Δ : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) Δ, Real.exp (-ρ * t)

theorem deterministicFlow_eq {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    deterministicFlow ρ Δ = (1 - deterministicDiscount ρ Δ) / ρ := by
  unfold deterministicFlow deterministicDiscount
  rw [← intervalIntegral.integral_of_le hΔ,
    ← intervalIntegral.integral_Ioi_sub_Ioi
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hρ) 0) hΔ,
    integral_exp_mul_Ioi (neg_neg_of_pos hρ),
    integral_exp_mul_Ioi (neg_neg_of_pos hρ)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

theorem deterministicFlow_pos {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) :
    0 < deterministicFlow ρ Δ := by
  rw [deterministicFlow_eq hρ hΔ.le]
  exact div_pos (sub_pos.mpr (deterministicDiscount_lt_one hρ hΔ)) hρ

end MathEconLib.Examples.Econometrics.DynamicChoice.Clock
