/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A two-price duopoly with multiple quantal response equilibria

The logit demand game has prices 3 and 4, unit marginal cost, and a unit outside
attraction. At noise `1 / 100`, three disjoint intervals contain symmetric
quantal response equilibria.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly

/-- The two admissible prices. -/
def actionPrice (high : Bool) : ℕ := if high then 4 else 3
/-- Attraction 2^(5-p), with unit outside attraction. -/
def actionAttraction (high : Bool) : ℝ := 2 ^ (5 - actionPrice high)
/-- Unit marginal cost and the logit share determine profit. -/
def profit (own rival : Bool) : ℝ :=
  ((actionPrice own : ℝ) - 1) * actionAttraction own /
    (1 + actionAttraction own + actionAttraction rival)

theorem profit_table : profit false false = 8 / 9 ∧ profit false true = 8 / 7 ∧
    profit true false = 6 / 7 ∧ profit true true = 6 / 5 := by
  norm_num [profit, actionAttraction, actionPrice]

/-- Profit from price 3 when the rival uses price 4 with probability x. -/
def lowProfit (x : ℝ) : ℝ := (1 - x) * (8 / 9) + x * (8 / 7)
/-- Profit from price 4 in the same symmetric two-action game. -/
def highProfit (x : ℝ) : ℝ := (1 - x) * (6 / 7) + x * (6 / 5)

theorem expected_profit (x : ℝ) (high : Bool) :
    (1 - x) * profit high false + x * profit high true =
      if high then highProfit x else lowProfit x := by
  cases high <;> norm_num [profit, actionAttraction, actionPrice, highProfit, lowProfit]

theorem profit_difference (x : ℝ) :
    highProfit x - lowProfit x = -2 / 63 + (4 / 45) * x := by
  unfold highProfit lowProfit
  ring

/-- Probability of the high price at noise 1/100. -/
def response (x : ℝ) : ℝ := 1 / (1 + Real.exp (-(-2 / 63 + (4 / 45) * x) / (1 / 100)))

/-- The scalar response is the finite-game logit probability of price 4. -/
theorem response_eq_quantal (x : ℝ) : response x =
    QuantalPricing.response (1 / 100)
      (fun high : Bool ↦ if high then highProfit x else lowProfit x) true := by
  have he : Real.exp (-(-2 / 63 + (4 / 45) * x) / (1 / 100)) *
      Real.exp (highProfit x / (1 / 100)) = Real.exp (lowProfit x / (1 / 100)) := by
    rw [← Real.exp_add]
    congr 1
    rw [← profit_difference]
    ring
  simp only [response, QuantalPricing.response, Fintype.sum_bool, Bool.false_eq_true,
    ite_true, ite_false]
  have hden : 1 + Real.exp (-(-2 / 63 + (4 / 45) * x) / (1 / 100)) ≠ 0 := by positivity
  have hsum : Real.exp (highProfit x / (1 / 100)) +
      Real.exp (lowProfit x / (1 / 100)) ≠ 0 := by positivity
  apply (div_eq_div_iff hden hsum).mpr
  nlinarith

theorem response_continuous : Continuous response := by
  unfold response
  fun_prop (disch := intro x; positivity)

theorem response_zero_pos : 0 < response 0 := by
  unfold response
  positivity

theorem response_one_lt : response 1 < 1 := by
  unfold response
  apply (div_lt_one (by positivity)).mpr
  linarith [Real.exp_pos (-(-2 / 63 + (4 / 45) * (1 : ℝ)) / (1 / 100))]

theorem response_tenth_lt : response (1 / 10) < 1 / 10 := by
  have hexp : 9 < Real.exp ((16 : ℝ) / 7) := by
    have h := Real.sum_le_exp_of_nonneg (x := (16 : ℝ) / 7) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at h
    linarith
  unfold response
  norm_num
  rw [← one_div]
  apply (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp ((16 : ℝ) / 7))).mpr
  linarith

theorem half_lt_response_half : 1 / 2 < response (1 / 2) := by
  have hexp : Real.exp (-(80 : ℝ) / 63) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold response
  norm_num
  rw [← one_div]
  simp only [neg_div] at hexp
  apply (lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (-((80 : ℝ) / 63)))).mpr
  linarith

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f b) (f a) from ⟨hb.le, ha.le⟩)
  refine ⟨x, ⟨?_, ?_⟩, hfx⟩
  · rcases hx.1.eq_or_lt with h | h
    · subst x
      linarith
    · exact h
  · rcases hx.2.eq_or_lt with h | h
    · subst x
      linarith
    · exact h

/-- Three distinct symmetric fixed points, certified by disjoint open intervals. -/
theorem three_fixed_points : ∃ x y z : ℝ,
    x ∈ Set.Ioo 0 (1 / 10) ∧ y ∈ Set.Ioo (1 / 10) (1 / 2) ∧
    z ∈ Set.Ioo (1 / 2) 1 ∧ response x = x ∧ response y = y ∧ response z = z := by
  have hc : Continuous (fun x ↦ response x - x) := response_continuous.sub continuous_id
  have h0 : 0 < response 0 - 0 := by linarith [response_zero_pos]
  have h1 : response 1 - 1 < 0 := by linarith [response_one_lt]
  have ht : response (1 / 10) - 1 / 10 < 0 := by linarith [response_tenth_lt]
  have hh : 0 < response (1 / 2) - 1 / 2 := by linarith [half_lt_response_half]
  obtain ⟨x, hx, hfx⟩ := crossing hc (by norm_num : (0 : ℝ) < 1 / 10) h0 ht
  obtain ⟨y, hy, hfy⟩ := crossing hc.neg (by norm_num : (1 : ℝ) / 10 < 1 / 2)
    (neg_pos.mpr ht) (neg_neg_of_pos hh)
  obtain ⟨z, hz, hfz⟩ := crossing hc (by norm_num : (1 : ℝ) / 2 < 1) hh h1
  refine ⟨x, y, z, hx, hy, hz, sub_eq_zero.mp hfx, ?_, sub_eq_zero.mp hfz⟩
  exact sub_eq_zero.mp (neg_eq_zero.mp hfy)

/-- A symmetric logit equilibrium of the two-price game at noise 1/100. -/
def IsSymmetricQRE (x : ℝ) : Prop := x ∈ Set.Ioo (0 : ℝ) 1 ∧
  QuantalPricing.response (1 / 100)
    (fun high ↦ (1 - x) * profit high false + x * profit high true) true = x

theorem three_symmetric_qre : ∃ x y z : ℝ,
    x < y ∧ y < z ∧ IsSymmetricQRE x ∧ IsSymmetricQRE y ∧ IsSymmetricQRE z := by
  obtain ⟨x, y, z, hx, hy, hz, hfx, hfy, hfz⟩ := three_fixed_points
  have hq (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hf : response a = a) :
      IsSymmetricQRE a := by
    refine ⟨ha, ?_⟩
    simp_rw [expected_profit]
    rw [← response_eq_quantal]
    exact hf
  refine ⟨x, y, z, hx.2.trans hy.1, hy.2.trans hz.1, ?_, ?_, ?_⟩
  · exact hq x ⟨hx.1, hx.2.trans (by norm_num)⟩ hfx
  · exact hq y ⟨(by norm_num : (0 : ℝ) < 1 / 10).trans hy.1,
      hy.2.trans (by norm_num)⟩ hfy
  · exact hq z ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hz.1, hz.2⟩ hfz

end MathEconLib.Examples.Econometrics.QuantalPricing.Duopoly
