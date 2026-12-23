/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MixedLogit
import Mathlib.Tactic

/-!
# A sharp consumer-welfare threshold for joint pricing

The actual mixed-logit evaluator supplies all profits in this two-product market.
Joint profits and money-metric consumer surplus are strictly aligned below
`h = 1 / 2`, strictly opposed above it, and profits tie at the threshold.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

/-- A unit mass of homogeneous consumers and two products priced at 3 or 4. -/
def industry (h : ℝ) : Market Bool Unit Unit (fun _ ↦ Bool) where
  price _ a _ := if a then 4 else 3
  base _ := Real.log h + 3 * Real.log 2
  taste _ _ := 0
  alpha _ := Real.log 2
  weight _ := 1
  size := 1
  alpha_pos _ := Real.log_pos (by norm_num)
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  size_pos := one_pos

/-- Both products are offered at the low price of 3. -/
def low : Bool → Bool := fun _ ↦ false

/-- Both products are offered at the high price of 4. -/
def high : Bool → Bool := fun _ ↦ true

/-- Total operating profit across the two products at unit marginal cost. -/
def profit (h : ℝ) (s : Bool → Bool) : ℝ :=
  ∑ i, (industry h).earnings (fun _ _ ↦ 1) i s

/-- Money-metric logit inclusive value, relative to the unit outside attraction. -/
def surplus (h : ℝ) (s : Bool → Bool) : ℝ :=
  Real.log (1 + ∑ k, Real.exp ((industry h).base k +
    (industry h).adjustment s () k)) / Real.log 2

theorem attraction_eq {h : ℝ} (hh : 0 < h) (s : Bool → Bool) (i : Bool) :
    Real.exp ((industry h).base (i, ()) + (industry h).adjustment s () (i, ())) =
      if s i then h / 2 else h := by
  simp only [industry, Market.adjustment]
  cases hs : s i
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub]
    rw [show Real.log h + 3 * Real.log 2 + -(Real.log 2 * 3) = Real.log h by ring]
    exact Real.exp_log hh
  · simp only [↓reduceIte, zero_sub]
    rw [show Real.log h + 3 * Real.log 2 + -(Real.log 2 * 4) =
      Real.log h - Real.log 2 by ring, Real.exp_sub, Real.exp_log hh,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The profit table is obtained from the market's actual share evaluator. -/
theorem profit_eq {h : ℝ} (hh : 0 < h) (s : Bool → Bool) :
    profit h s =
      if s false then (if s true then 3*h/(1+h) else 7*h/(2+3*h))
      else (if s true then 7*h/(2+3*h) else 4*h/(1+2*h)) := by
  unfold profit
  simp only [Market.earnings_eq, Fintype.sum_bool, Fintype.sum_unique,
    Market.quantity_eq, Fintype.sum_prod_type, show (default : Unit) = () by rfl,
    attraction_eq hh]
  change ((if s true then 4 else 3) - 1) *
    (1 * (1 * (if s true then h/2 else h) /
      (1 + ((if s true then h/2 else h) + (if s false then h/2 else h))))) +
    ((if s false then 4 else 3) - 1) *
    (1 * (1 * (if s false then h/2 else h) /
      (1 + ((if s true then h/2 else h) + (if s false then h/2 else h))))) = _
  cases h₀ : s false <;> cases h₁ : s true <;> simp <;>
    field_simp <;> ring

theorem surplus_eq {h : ℝ} (hh : 0 < h) (s : Bool → Bool) :
    surplus h s = Real.log (if s false then (if s true then 1+h else 1+3*h/2)
      else (if s true then 1+3*h/2 else 1+2*h)) / Real.log 2 := by
  unfold surplus
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool, attraction_eq hh]
  congr 2
  cases h₀ : s false <;> cases h₁ : s true <;> simp <;> ring

theorem value_order {h : ℝ} (hh : 0 < h) :
    Real.log (1+h) / Real.log 2 < Real.log (1+3*h/2) / Real.log 2 ∧
    Real.log (1+3*h/2) / Real.log 2 < Real.log (1+2*h) / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> apply (div_lt_div_iff_of_pos_right hl).2 <;>
    apply Real.log_lt_log (by positivity) <;> linarith

private theorem profit_order_low {h : ℝ} (hh : 0 < h) (ht : h < 1 / 2) :
    3*h/(1+h) < 7*h/(2+3*h) ∧ 7*h/(2+3*h) < 4*h/(1+2*h) := by
  constructor <;> apply (div_lt_div_iff₀ (by positivity) (by positivity)).2 <;> nlinarith

private theorem profit_order_high {h : ℝ} (hh : 0 < h) (ht : 1 / 2 < h) :
    4*h/(1+2*h) < 7*h/(2+3*h) ∧ 7*h/(2+3*h) < 3*h/(1+h) := by
  constructor <;> apply (div_lt_div_iff₀ (by positivity) (by positivity)).2 <;> nlinarith

private theorem profile_eq (s : Bool → Bool) (a : Bool) (h₀ : s false = a)
    (h₁ : s true = a) : s = fun _ ↦ a := by
  funext i
  cases i <;> assumption

theorem surplus_lt_low {h : ℝ} (hh : 0 < h) {s : Bool → Bool} (hs : s ≠ low) :
    surplus h s < surplus h low := by
  have hv := value_order hh
  rw [surplus_eq hh, surplus_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;> simp only [low, ↓reduceIte]
  · exact (hs (profile_eq s false h₀ h₁)).elim
  · exact hv.2
  · exact hv.2
  · exact hv.1.trans hv.2

theorem surplus_high_lt {h : ℝ} (hh : 0 < h) {s : Bool → Bool} (hs : s ≠ high) :
    surplus h high < surplus h s := by
  have hv := value_order hh
  rw [surplus_eq hh, surplus_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;> simp only [high, ↓reduceIte]
  · exact hv.1.trans hv.2
  · exact hv.1
  · exact hv.1
  · exact (hs (profile_eq s true h₀ h₁)).elim

theorem profit_lt_low {h : ℝ} (hh : 0 < h) (ht : h < 1 / 2) {s : Bool → Bool}
    (hs : s ≠ low) : profit h s < profit h low := by
  have hv := profit_order_low hh ht
  rw [profit_eq hh, profit_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;> simp only [low, ↓reduceIte]
  · exact (hs (profile_eq s false h₀ h₁)).elim
  · exact hv.2
  · exact hv.2
  · exact hv.1.trans hv.2

theorem profit_lt_high {h : ℝ} (hh : 0 < h) (ht : 1 / 2 < h) {s : Bool → Bool}
    (hs : s ≠ high) : profit h s < profit h high := by
  have hv := profit_order_high hh ht
  rw [profit_eq hh, profit_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;> simp only [high, ↓reduceIte]
  · exact hv.1.trans hv.2
  · exact hv.2
  · exact hv.2
  · exact (hs (profile_eq s true h₀ h₁)).elim

theorem profit_strict_mono {h : ℝ} (hh : 0 < h) (ht : h < 1 / 2)
    {s t : Bool → Bool} (hst : surplus h s < surplus h t) : profit h s < profit h t := by
  have hv := value_order hh
  have hp := profit_order_low hh ht
  rw [surplus_eq hh, surplus_eq hh] at hst
  rw [profit_eq hh, profit_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;>
    cases h₂ : t false <;> cases h₃ : t true <;>
    simp only [h₀, h₁, h₂, h₃, ↓reduceIte] at * <;> grind

theorem profit_strict_anti {h : ℝ} (hh : 0 < h) (ht : 1 / 2 < h)
    {s t : Bool → Bool} (hst : surplus h s < surplus h t) : profit h t < profit h s := by
  have hv := value_order hh
  have hp := profit_order_high hh ht
  rw [surplus_eq hh, surplus_eq hh] at hst
  rw [profit_eq hh, profit_eq hh]
  cases h₀ : s false <;> cases h₁ : s true <;>
    cases h₂ : t false <;> cases h₃ : t true <;>
    simp only [h₀, h₁, h₂, h₃, ↓reduceIte] at * <;> grind

theorem profit_half (s : Bool → Bool) : profit (1 / 2) s = 1 := by
  rw [profit_eq (by norm_num)]
  cases h₀ : s false <;> cases h₁ : s true <;> norm_num [h₀, h₁]

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
