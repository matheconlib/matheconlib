/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cost and noise identification from actual logit response probabilities

Quantities and revenues are conditional expected quantities and revenues against
one maintained opponent distribution. Across markets, the parameters identified
below are common. Injectivity is an explicit rank assumption on observed
quantity differences and, for unknown noise, observed log odds.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing
open scoped BigOperators
variable {A J : Type*} [Fintype A] [Fintype J]

/-- Log odds against a reference action. -/
def logOdds (p : A → ℝ) (r a : A) : ℝ := Real.log (p a) - Real.log (p r)

/-- Conditional expected profit at constant marginal costs. -/
def profit (Q : A → J → ℝ) (R : A → ℝ) (c : J → ℝ) (a : A) : ℝ :=
  R a - ∑ j, Q a j * c j

/-- Strictly positive normalized probabilities are determined by their log odds. -/
theorem eq_of_logOdds_eq {p q : A → ℝ} (r : A)
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp₁ : ∑ a, p a = 1) (hq₁ : ∑ a, q a = 1)
    (h : ∀ a, logOdds p r a = logOdds q r a) : p = q := by
  have he (a : A) : p a * q r = q a * p r := by
    have hl := h a
    unfold logOdds at hl
    rw [← Real.log_div (hp a).ne' (hp r).ne',
      ← Real.log_div (hq a).ne' (hq r).ne'] at hl
    have hd : p a / p r = q a / q r := by
      have := congrArg Real.exp hl
      simpa only [Real.exp_log (div_pos (hp a) (hp r)),
        Real.exp_log (div_pos (hq a) (hq r))] using this
    exact (div_eq_div_iff (hp r).ne' (hq r).ne').mp hd
  have hr : q r = p r := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ ↦ he a)
    simpa only [← Finset.sum_mul, hp₁, hq₁, one_mul] using hs
  funext a
  exact mul_right_cancel₀ (hp r).ne' (by simpa only [hr] using he a)

/-- The log-odds equations characterize the actual normalized logit response. -/
theorem response_iff_logOdds [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (u : A → ℝ) (p : A → ℝ) (r : A)
    (hp : ∀ a, 0 < p a) (hp₁ : ∑ a, p a = 1) :
    p = response τ u ↔ ∀ a, τ * logOdds p r a = u a - u r := by
  have hr (a : A) : τ * logOdds (response τ u) r a = u a - u r := by
    simp only [logOdds, mul_sub, log_response hτ]
    ring
  constructor
  · rintro rfl
    exact hr
  · intro h
    apply eq_of_logOdds_eq r hp (response_pos τ u) hp₁ (response_simplex τ u).2
    intro a
    apply mul_left_cancel₀ hτ.ne'
    exact (h a).trans (hr a).symm

/-- Exact cost inversion equation; the probabilities are logit if and only if
all revenue differences equal cost differences plus noise times log odds. -/
theorem response_profit_iff [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (Q : A → J → ℝ) (R : A → ℝ) (c : J → ℝ) (p : A → ℝ) (r : A)
    (hp : ∀ a, 0 < p a) (hp₁ : ∑ a, p a = 1) :
    p = response τ (profit Q R c) ↔
      ∀ a, (∑ j, (Q a j - Q r j) * c j) + τ * logOdds p r a = R a - R r := by
  rw [response_iff_logOdds hτ _ p r hp hp₁]
  apply forall_congr'
  intro a
  simp only [profit, sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

variable {M : Type*}

/-- Stacked conditional quantity differences across markets. -/
def quantityMap (Q : M → A → J → ℝ) (r : M → A) (c : J → ℝ) : M → A → ℝ :=
  fun m a ↦ ∑ j, (Q m a j - Q m (r m) j) * c j

/-- Stacked coefficients for common cost and common unknown noise. -/
def jointMap (Q : M → A → J → ℝ) (p : M → A → ℝ) (r : M → A)
    (θ : (J → ℝ) × ℝ) : M → A → ℝ :=
  fun m a ↦ quantityMap Q r θ.1 m a + θ.2 * logOdds (p m) (r m) a

omit [Fintype A] in
/-- The nullspace formulation of the quantity rank condition. -/
theorem quantityMap_injective_of_nullspace
    (Q : M → A → J → ℝ) (r : M → A)
    (hzero : ∀ v, quantityMap Q r v = 0 → v = 0) :
    Function.Injective (quantityMap Q r) := by
  intro c d h
  apply sub_eq_zero.mp
  apply hzero
  funext m a
  have hh := congrFun (congrFun h m) a
  change (∑ j, (Q m a j - Q m (r m) j) * (c j - d j)) = 0
  simpa only [quantityMap, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hh

omit [Fintype A] in
/-- The nullspace formulation of joint cost and noise rank. -/
theorem jointMap_injective_of_nullspace
    (Q : M → A → J → ℝ) (p : M → A → ℝ) (r : M → A)
    (hzero : ∀ θ, jointMap Q p r θ = 0 → θ = 0) :
    Function.Injective (jointMap Q p r) := by
  intro θ η h
  apply sub_eq_zero.mp
  apply hzero
  funext m a
  have hh := congrFun (congrFun h m) a
  change (∑ j, (Q m a j - Q m (r m) j) * (θ.1 j - η.1 j)) +
    (θ.2 - η.2) * logOdds (p m) (r m) a = 0
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
  change (∑ j, (Q m a j - Q m (r m) j) * θ.1 j) +
    θ.2 * logOdds (p m) (r m) a =
    (∑ j, (Q m a j - Q m (r m) j) * η.1 j) +
    η.2 * logOdds (p m) (r m) a at hh
  simp only [sub_mul, Finset.sum_sub_distrib] at hh
  linarith

/-- Full column rank of quantity differences identifies a common cost vector
when the common noise parameter is known. -/
theorem fixed_noise_cost_identification [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (Q : M → A → J → ℝ) (R : M → A → ℝ) (p : M → A → ℝ) (r : M → A)
    (hrank : Function.Injective (quantityMap Q r)) {c d : J → ℝ}
    (hc : ∀ m, p m = response τ (profit (Q m) (R m) c))
    (hd : ∀ m, p m = response τ (profit (Q m) (R m) d)) : c = d := by
  apply hrank
  funext m a
  have hp : ∀ a, 0 < p m a := by rw [hc m]; exact response_pos _ _
  have hp₁ : ∑ a, p m a = 1 := by rw [hc m]; exact (response_simplex _ _).2
  have h₁ := (response_profit_iff hτ (Q m) (R m) c (p m) (r m) hp hp₁).mp (hc m) a
  have h₂ := (response_profit_iff hτ (Q m) (R m) d (p m) (r m) hp hp₁).mp (hd m) a
  change (∑ j, (Q m a j - Q m (r m) j) * c j) =
    (∑ j, (Q m a j - Q m (r m) j) * d j)
  linarith

/-- Full column rank after adding the log-odds column identifies both a common
cost vector and common noise parameter from repeated conditional games. -/
theorem joint_cost_noise_identification [Nonempty A]
    (Q : M → A → J → ℝ) (R : M → A → ℝ) (p : M → A → ℝ) (r : M → A)
    (hrank : Function.Injective (jointMap Q p r)) {c d : J → ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hc : ∀ m, p m = response τ (profit (Q m) (R m) c))
    (hd : ∀ m, p m = response σ (profit (Q m) (R m) d)) : c = d ∧ τ = σ := by
  have he : (c, τ) = (d, σ) := by
    apply hrank
    funext m a
    have hp : ∀ a, 0 < p m a := by rw [hc m]; exact response_pos _ _
    have hp₁ : ∑ a, p m a = 1 := by rw [hc m]; exact (response_simplex _ _).2
    exact ((response_profit_iff hτ (Q m) (R m) c (p m) (r m) hp hp₁).mp (hc m) a).trans
      ((response_profit_iff hσ (Q m) (R m) d (p m) (r m) hp hp₁).mp (hd m) a).symm
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- With one cost coefficient and unknown noise, two equations identify both
parameters when their quantity/log-odds rows have nonzero determinant. -/
theorem scalar_two_equation_identification
    {q₁ q₂ l₁ l₂ y₁ y₂ c d τ σ : ℝ}
    (hdet : q₁ * l₂ - q₂ * l₁ ≠ 0)
    (hc₁ : q₁ * c + τ * l₁ = y₁) (hc₂ : q₂ * c + τ * l₂ = y₂)
    (hd₁ : q₁ * d + σ * l₁ = y₁) (hd₂ : q₂ * d + σ * l₂ = y₂) :
    c = d ∧ τ = σ := by
  have hx : (q₁ * l₂ - q₂ * l₁) * (c - d) = 0 := by
    linear_combination l₂ * hc₁ - l₁ * hc₂ - l₂ * hd₁ + l₁ * hd₂
  have hy : (q₁ * l₂ - q₂ * l₁) * (τ - σ) = 0 := by
    linear_combination q₁ * hc₂ - q₂ * hc₁ - q₁ * hd₂ + q₂ * hd₁
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩

/-- A directly checkable two-market determinant condition for identifying one
common scalar cost and one common noise level from actual logit responses. -/
theorem scalar_two_market_identification [Nonempty A]
    (Q R p : Fin 2 → A → ℝ) (r a : Fin 2 → A)
    (hdet : (Q 0 (a 0) - Q 0 (r 0)) * logOdds (p 1) (r 1) (a 1) -
      (Q 1 (a 1) - Q 1 (r 1)) * logOdds (p 0) (r 0) (a 0) ≠ 0)
    {c d τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hc : ∀ m, p m = response τ (fun b ↦ R m b - Q m b * c))
    (hd : ∀ m, p m = response σ (fun b ↦ R m b - Q m b * d)) :
    c = d ∧ τ = σ := by
  have equation {v θ : ℝ} (hθ : 0 < θ)
      (h : ∀ m, p m = response θ (fun b ↦ R m b - Q m b * v)) (m : Fin 2) :
      (Q m (a m) - Q m (r m)) * v + θ * logOdds (p m) (r m) (a m) =
        R m (a m) - R m (r m) := by
    have h₁ := log_response hθ (fun b ↦ R m b - Q m b * v) (a m)
    have h₂ := log_response hθ (fun b ↦ R m b - Q m b * v) (r m)
    rw [← h m] at h₁ h₂
    unfold logOdds
    linear_combination h₁ - h₂
  exact scalar_two_equation_identification hdet
    (equation hτ hc 0) (equation hτ hc 1) (equation hσ hd 0) (equation hσ hd 1)

end MathEconLib.Examples.Econometrics.QuantalPricing
