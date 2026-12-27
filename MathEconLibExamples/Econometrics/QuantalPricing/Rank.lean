/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Identification
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary and sufficient rank conditions at an existing logit fit

Costs range over all real vectors. Noise is strictly positive. Existence of a
fit is an explicit premise, so vacuous uniqueness is never confused with rank.
A nonzero joint null direction can be added or subtracted according to its
noise component, preserving positivity and producing a second fit.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing
open scoped BigOperators

section Linear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Uniqueness in one nonempty linear fiber is equivalent to injectivity. -/
theorem linear_fiber_unique_iff_injective (L : V →ₗ[ℝ] W) (x : V) :
    (∀ y, L y = L x → y = x) ↔ Function.Injective L := by
  constructor
  · intro hu y z h
    have hv : L (y - z) = 0 := by simp [map_sub, h]
    have hx : x + (y - z) = x := hu _ (by simp [map_add, hv])
    have hz : y - z = 0 := add_left_cancel (hx.trans (add_zero x).symm)
    exact sub_eq_zero.mp hz
  · intro hi y h
    exact hi h

/-- Restricting one linear coordinate to be positive does not change the rank
criterion at an existing positive point: choose the sign of a null direction. -/
theorem positive_linear_fiber_unique_iff_injective
    (L : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) (x : V) (hx : 0 < f x) :
    (∀ y, 0 < f y → L y = L x → y = x) ↔ Function.Injective L := by
  constructor
  · intro hu y z h
    have hv : L (y - z) = 0 := by simp [map_sub, h]
    by_cases hs : 0 ≤ f (y - z)
    · have he : x + (y - z) = x := hu _
        (by rw [map_add]; linarith) (by simp [map_add, hv])
      exact sub_eq_zero.mp (add_left_cancel (he.trans (add_zero x).symm))
    · have he : x - (y - z) = x := hu _
        (by rw [map_sub]; linarith) (by simp [map_sub, hv])
      have hz : y - z = 0 := by
        have := sub_eq_self.mp he
        exact this
      exact sub_eq_zero.mp hz
  · intro hi y _ h
    exact hi h
end Linear

variable {M A J : Type*} [Fintype A] [Fintype J]

/-- The quantity design, bundled as a linear map. -/
def quantityLinearMap (Q : M → A → J → ℝ) (r : M → A) :
    (J → ℝ) →ₗ[ℝ] (M → A → ℝ) where
  toFun := quantityMap Q r
  map_add' c d := by
    funext m a
    simp [quantityMap, mul_add, Finset.sum_add_distrib]
  map_smul' k c := by
    funext m a
    simp [quantityMap, Finset.mul_sum, mul_left_comm]

/-- The augmented design, including the observed log-odds column. -/
def jointLinearMap (Q : M → A → J → ℝ) (p : M → A → ℝ) (r : M → A) :
    ((J → ℝ) × ℝ) →ₗ[ℝ] (M → A → ℝ) where
  toFun := jointMap Q p r
  map_add' θ η := by
    funext m a
    simp only [jointMap, quantityMap, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' k θ := by
    funext m a
    simp [jointMap, quantityMap, Finset.mul_sum, mul_add, mul_assoc, mul_left_comm]

/-- Given one actual fit, fixed-noise cost uniqueness is equivalent to full
column rank. All candidate costs are unrestricted real vectors. -/
theorem fixed_noise_unique_iff_rank [Nonempty A] {τ : ℝ} (hτ : 0 < τ)
    (Q : M → A → J → ℝ) (R : M → A → ℝ) (p : M → A → ℝ) (r : M → A)
    {c : J → ℝ} (hc : ∀ m, p m = response τ (profit (Q m) (R m) c)) :
    (∀ d, (∀ m, p m = response τ (profit (Q m) (R m) d)) → d = c) ↔
      Function.Injective (quantityMap Q r) := by
  constructor
  · intro hu
    apply (linear_fiber_unique_iff_injective (quantityLinearMap Q r) c).mp
    intro d he
    apply hu
    intro m
    have hp : ∀ a, 0 < p m a := by rw [hc m]; exact response_pos _ _
    have hp₁ : ∑ a, p m a = 1 := by rw [hc m]; exact (response_simplex _ _).2
    apply (response_profit_iff hτ (Q m) (R m) d (p m) (r m) hp hp₁).mpr
    intro a
    have hh := congrFun (congrFun he m) a
    change quantityMap Q r d m a = quantityMap Q r c m a at hh
    change quantityMap Q r d m a + τ * logOdds (p m) (r m) a = _
    rw [hh]
    exact (response_profit_iff hτ (Q m) (R m) c (p m) (r m) hp hp₁).mp (hc m) a
  · intro hrank d hd
    exact fixed_noise_cost_identification hτ Q R p r hrank hd hc

/-- Given one actual fit with positive noise, joint uniqueness of unrestricted
real costs and positive noise is equivalent to augmented full column rank. -/
theorem joint_unique_iff_rank [Nonempty A]
    (Q : M → A → J → ℝ) (R : M → A → ℝ) (p : M → A → ℝ) (r : M → A)
    {c : J → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hc : ∀ m, p m = response τ (profit (Q m) (R m) c)) :
    (∀ d σ, 0 < σ → (∀ m, p m = response σ (profit (Q m) (R m) d)) →
      d = c ∧ σ = τ) ↔ Function.Injective (jointMap Q p r) := by
  constructor
  · intro hu
    apply (positive_linear_fiber_unique_iff_injective (jointLinearMap Q p r)
      (LinearMap.snd ℝ (J → ℝ) ℝ) (c, τ) hτ).mp
    rintro ⟨d, σ⟩ hσ he
    have hd : ∀ m, p m = response σ (profit (Q m) (R m) d) := by
      intro m
      have hp : ∀ a, 0 < p m a := by rw [hc m]; exact response_pos _ _
      have hp₁ : ∑ a, p m a = 1 := by rw [hc m]; exact (response_simplex _ _).2
      apply (response_profit_iff hσ (Q m) (R m) d (p m) (r m) hp hp₁).mpr
      intro a
      have hh := congrFun (congrFun he m) a
      change jointMap Q p r (d, σ) m a = jointMap Q p r (c, τ) m a at hh
      exact hh.trans
        ((response_profit_iff hτ (Q m) (R m) c (p m) (r m) hp hp₁).mp (hc m) a)
    obtain ⟨hdc, hστ⟩ := hu d σ hσ hd
    exact Prod.ext hdc hστ
  · intro hrank d σ hσ hd
    exact joint_cost_noise_identification Q R p r hrank hσ hτ hd hc

end MathEconLib.Examples.Econometrics.QuantalPricing
