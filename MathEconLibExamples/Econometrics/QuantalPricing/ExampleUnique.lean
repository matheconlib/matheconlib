/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Example
import Mathlib.Tactic

/-!
# High-noise uniqueness in the two-price duopoly

The scalar logit response has Lipschitz constant `1 / (45 * τ)` at positive
noise. Above `1 / 45`, this gives uniqueness among all two-player equilibrium
pairs and an a posteriori error bound from the scalar fixed-point residual.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- The probability of price 4 at an arbitrary noise level. -/
def highResponse (τ x : ℝ) : ℝ :=
  Real.exp (highProfit x / τ) /
    (Real.exp (highProfit x / τ) + Real.exp (lowProfit x / τ))

theorem highResponse_eq_quantal (τ x : ℝ) : highResponse τ x =
    QuantalPricing.response τ
      (fun high : Bool ↦ if high then highProfit x else lowProfit x) true := by
  simp [highResponse, QuantalPricing.response]

theorem highResponse_pos (τ x : ℝ) : 0 < highResponse τ x := by
  unfold highResponse
  positivity

theorem highResponse_lt_one (τ x : ℝ) : highResponse τ x < 1 := by
  unfold highResponse
  apply (div_lt_one (by positivity)).mpr
  linarith [Real.exp_pos (lowProfit x / τ)]

theorem highResponse_continuous (τ : ℝ) : Continuous (highResponse τ) := by
  unfold highResponse highProfit lowProfit
  fun_prop (disch := intro x; positivity)

private theorem binary_gap (p q : Bool → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    QuantalPricing.gap p q = 2 * |p true - q true| := by
  simp only [Fintype.sum_bool] at hp hq
  have he : p false - q false = -(p true - q true) := by linarith
  simp [QuantalPricing.gap, he, two_mul, abs_sub_comm]

/-- The binary logit contraction bound, valid for unequal opponent probabilities. -/
theorem highResponse_bound {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    4 * τ * |highResponse τ x - highResponse τ y| ≤ (4 / 45) * |x - y| := by
  let u : Bool → ℝ := fun high ↦ if high then highProfit x else lowProfit x
  let v : Bool → ℝ := fun high ↦ if high then highProfit y else lowProfit y
  have hdiff (a b : Bool) : (u a - u b) - (v a - v b) ≤ (4 / 45) * |x - y| := by
    have h₁ := le_abs_self (x - y)
    have h₂ := neg_le_abs (x - y)
    cases a <;> cases b <;> simp [u, v, highProfit, lowProfit] <;> nlinarith [abs_nonneg (x-y)]
  have h := QuantalPricing.response_bound hτ hdiff
  rw [binary_gap _ _ (QuantalPricing.response_simplex τ u).2
    (QuantalPricing.response_simplex τ v).2] at h
  rw [highResponse_eq_quantal, highResponse_eq_quantal]
  dsimp [u, v] at h
  nlinarith

/-- At high noise, the scalar residual bounds distance to any fixed point. -/
theorem highResponse_residual_bound {τ xStar : ℝ} (hτ : 1 / 45 < τ)
    (hfixed : highResponse τ xStar = xStar) (x : ℝ) :
    |x - xStar| ≤ |x - highResponse τ x| / (1 - 1 / (45 * τ)) := by
  have ht : 0 < τ := by linarith
  have hden : 0 < 1 - 1 / (45 * τ) := by
    have : 1 / (45 * τ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hbound := highResponse_bound ht x xStar
  rw [hfixed] at hbound
  have hlip : |highResponse τ x - xStar| ≤ |x - xStar| / (45 * τ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have htriangle := abs_sub_le x (highResponse τ x) xStar
  apply (le_div_iff₀ hden).mpr
  rw [div_eq_mul_one_div] at hlip
  nlinarith

/-- Both players independently logit respond to the other's mixing probability. -/
def IsQREPair (τ x y : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧
    x = highResponse τ y ∧ y = highResponse τ x

/-- The low-noise example uses exactly the same two-player equilibrium definition. -/
theorem isSymmetricQRE_iff_pair (x : ℝ) :
    IsSymmetricQRE x ↔ IsQREPair (1 / 100) x x := by
  unfold IsSymmetricQRE IsQREPair
  simp_rw [expected_profit, highResponse_eq_quantal]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨hx, hx, hr.symm, hr.symm⟩
  · rintro ⟨hx, _, hr, _⟩
    exact ⟨hx, hr.symm⟩

theorem three_low_noise_pairs : ∃ x y z : ℝ,
    x < y ∧ y < z ∧ IsQREPair (1 / 100) x x ∧
      IsQREPair (1 / 100) y y ∧ IsQREPair (1 / 100) z z := by
  simpa only [← isSymmetricQRE_iff_pair] using three_symmetric_qre

theorem exists_symmetric_qre (τ : ℝ) : ∃ x, IsQREPair τ x x := by
  have hc : Continuous (fun x ↦ highResponse τ x - x) :=
    (highResponse_continuous τ).sub continuous_id
  have h0 : 0 < highResponse τ 0 - 0 := by linarith [highResponse_pos τ 0]
  have h1 : highResponse τ 1 - 1 < 0 := by linarith [highResponse_lt_one τ 1]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (highResponse τ 1 - 1)
      (highResponse τ 0 - 0) from ⟨h1.le, h0.le⟩)
  have he : highResponse τ x = x := sub_eq_zero.mp hfx
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← he]
    exact ⟨highResponse_pos τ x, highResponse_lt_one τ x⟩
  exact ⟨x, hx', hx', he.symm, he.symm⟩

/-- High noise rules out multiplicity, including asymmetric candidate equilibria. -/
theorem qre_pair_unique {τ x y u v : ℝ} (hτ : 1 / 45 < τ)
    (hxy : IsQREPair τ x y) (huv : IsQREPair τ u v) : x = u ∧ y = v := by
  have ht : 0 < τ := by linarith
  have hx := highResponse_bound ht y v
  have hy := highResponse_bound ht x u
  rw [← hxy.2.2.1, ← huv.2.2.1] at hx
  rw [← hxy.2.2.2, ← huv.2.2.2] at hy
  have hz : |x-u| + |y-v| = 0 := by
    have hn := abs_nonneg (x-u)
    have hm := abs_nonneg (y-v)
    nlinarith
  constructor
  · exact sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith [abs_nonneg (y-v)]))
  · exact sub_eq_zero.mp (abs_eq_zero.mp (by nlinarith [abs_nonneg (x-u)]))

/-- There is exactly one two-player probability pair above the threshold 1/45. -/
theorem existsUnique_qre_pair {τ : ℝ} (hτ : 1 / 45 < τ) :
    ∃! p : ℝ × ℝ, IsQREPair τ p.1 p.2 := by
  obtain ⟨x, hx⟩ := exists_symmetric_qre τ
  refine ⟨(x, x), hx, ?_⟩
  intro p hp
  obtain ⟨h1, h2⟩ := qre_pair_unique hτ hp hx
  exact Prod.ext h1 h2

/-- Every unilateral change of action strictly reduces that player's profit. -/
def StrictPureNash (a b : Bool) : Prop :=
  (∀ d, d ≠ a → profit d b < profit a b) ∧
    (∀ d, d ≠ b → profit d a < profit b a)

theorem two_strict_pure_nash : StrictPureNash false false ∧ StrictPureNash true true := by
  norm_num [StrictPureNash, Bool.forall_bool, profit, actionAttraction, actionPrice]

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
