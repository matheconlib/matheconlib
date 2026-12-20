/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib

/-! Pins of the tax-function and bracket statements through the umbrella import. -/

public section

namespace MathEconLibTest.Taxation.Schedule

open Set MathEconLib.Taxation

theorem netIncome_pin (T : ℝ → ℝ) (x : ℝ) : netIncome T x = x - T x :=
  rfl

theorem averageRate_pin (T : ℝ → ℝ) (x : ℝ) : averageRate T x = T x / x :=
  rfl

theorem netIncome_lt_netIncome_iff_pin {T : ℝ → ℝ} {x y : ℝ} :
    netIncome T x < netIncome T y ↔ T y - T x < y - x :=
  netIncome_lt_netIncome_iff

theorem strictMonoOn_netIncome_pin {T : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, x < y → T y - T x < y - x) : StrictMonoOn (netIncome T) s :=
  strictMonoOn_netIncome h

theorem averageRate_zero_pin {T : ℝ → ℝ} : averageRate T 0 = 0 :=
  averageRate_zero

theorem averageRate_eq_slope_pin {T : ℝ → ℝ} (h0 : T 0 = 0) (x : ℝ) :
    averageRate T x = slope T 0 x :=
  averageRate_eq_slope h0 x

theorem monotoneOn_averageRate_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0) :
    MonotoneOn (averageRate T) (Ioi 0) :=
  monotoneOn_averageRate hT h0

theorem averageRate_le_div_sub_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T) (h0 : T 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) : averageRate T x ≤ (T y - T x) / (y - x) :=
  averageRate_le_div_sub hT h0 hx hxy

theorem averageRate_le_rightDeriv_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (h0 : T 0 = 0) {x : ℝ} (hx : 0 < x) : averageRate T x ≤ derivWithin T (Ici x) x :=
  averageRate_le_rightDeriv hT h0 hx

theorem sum_tax_le_tax_sum_pin {T : ℝ → ℝ} (hm : MonotoneOn (averageRate T) (Ioi 0))
    (h0 : T 0 = 0) {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, T (x i) ≤ T (∑ i ∈ s, x i) :=
  sum_tax_le_tax_sum hm h0 s hx

theorem tax_add_tax_le_pin {T : ℝ → ℝ} (hm : MonotoneOn (averageRate T) (Ioi 0))
    (h0 : T 0 = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : T a + T b ≤ T (a + b) :=
  tax_add_tax_le hm h0 ha hb

theorem sum_tax_le_tax_sum_of_convexOn_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (h0 : T 0 = 0) {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, T (x i) ≤ T (∑ i ∈ s, x i) :=
  sum_tax_le_tax_sum_of_convexOn hT h0 s hx

theorem card_mul_tax_div_card_le_sum_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.card * T ((∑ i ∈ s, x i) / s.card) ≤ ∑ i ∈ s, T (x i) :=
  card_mul_tax_div_card_le_sum hT s hs hx

theorem two_mul_tax_half_le_pin {T : ℝ → ℝ} (hT : ConvexOn ℝ (Ici 0) T) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 2 * T ((a + b) / 2) ≤ T a + T b :=
  two_mul_tax_half_le hT ha hb

/-! ## Regressions on the separate assumptions -/

/-- The upper bound needs a monotone average rate, not convexity: `x * min x 1 / 4` has average
rate `min x 1 / 4` but is not convex. -/
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min a 1 / 4 + b * min b 1 / 4 ≤ (a + b) * min (a + b) 1 / 4 := by
  have e : ∀ x : ℝ, 0 < x → averageRate (fun x ↦ x * min x 1 / 4) x = min x 1 / 4 :=
    fun x hx ↦ by
      simp only [averageRate]
      rw [div_right_comm]
      simp [hx.ne']
  exact tax_add_tax_le (T := fun x ↦ x * min x 1 / 4)
    (fun x hx y hy hxy ↦ by rw [e x hx, e y hy]; linarith [min_le_min hxy (le_refl (1 : ℝ))])
    (by simp) ha hb

/-- Equal sharing needs convexity only, not `T 0 = 0`. -/
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * (1 + (a + b) / 2) ≤ (1 + a) + (1 + b) :=
  two_mul_tax_half_le (T := fun x ↦ 1 + x)
    ((convexOn_const 1 (convex_Ici 0)).add (convexOn_id (convex_Ici 0))) ha hb

/-! ## Bracket schedules -/

theorem Brackets.tax_pin {k : ℕ} (b : Brackets k) (x : ℝ) :
    b.tax x = b.rate 0 * x +
      ∑ j : Fin k, (b.rate j.succ - b.rate j.castSucc) * max (x - b.threshold j) 0 :=
  rfl

theorem Brackets.tax_sub_tax_pin {k : ℕ} (b : Brackets k) (x y : ℝ) :
    b.tax y - b.tax x = b.rate 0 * (y - x) + ∑ j : Fin k, (b.rate j.succ - b.rate j.castSucc) *
      (max (y - b.threshold j) 0 - max (x - b.threshold j) 0) :=
  b.tax_sub_tax x y

theorem Brackets.tax_zero_pin {k : ℕ} (b : Brackets k) : b.tax 0 = 0 :=
  b.tax_zero

theorem Brackets.continuous_tax_pin {k : ℕ} (b : Brackets k) : Continuous b.tax :=
  b.continuous_tax

theorem Brackets.tax_sub_tax_le_pin {k : ℕ} (b : Brackets k) {ρ : ℝ} (hρ : ∀ j, b.rate j ≤ ρ)
    {x y : ℝ} (hxy : x ≤ y) : b.tax y - b.tax x ≤ ρ * (y - x) :=
  b.tax_sub_tax_le hρ hxy

theorem Brackets.tax_sub_tax_eq_rate_mul_pin {k : ℕ} (b : Brackets k) (j : Fin (k + 1))
    {x y : ℝ} (hxy : x ≤ y) (hx : ∀ i : Fin k, i.castSucc < j → b.threshold i ≤ x)
    (hy : ∀ i : Fin k, j ≤ i.castSucc → y ≤ b.threshold i) :
    b.tax y - b.tax x = b.rate j * (y - x) :=
  b.tax_sub_tax_eq_rate_mul j hxy hx hy

theorem Brackets.le_tax_sub_tax_pin {k : ℕ} (b : Brackets k) {ρ : ℝ} (hρ : ∀ j, ρ ≤ b.rate j)
    {x y : ℝ} (hxy : x ≤ y) : ρ * (y - x) ≤ b.tax y - b.tax x :=
  b.le_tax_sub_tax hρ hxy

theorem Brackets.tax_sub_tax_lt_pin {k : ℕ} (b : Brackets k) (h : ∀ j, b.rate j < 1) {x y : ℝ}
    (hxy : x < y) : b.tax y - b.tax x < y - x :=
  b.tax_sub_tax_lt h hxy

theorem Brackets.strictMono_netIncome_pin {k : ℕ} (b : Brackets k) (h : ∀ j, b.rate j < 1) :
    StrictMono (netIncome b.tax) :=
  b.strictMono_netIncome h

theorem Brackets.monotone_tax_pin {k : ℕ} (b : Brackets k) (h : ∀ j, 0 ≤ b.rate j) :
    Monotone b.tax :=
  b.monotone_tax h

theorem Brackets.tax_nonneg_pin {k : ℕ} (b : Brackets k) (h : ∀ j, 0 ≤ b.rate j) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ b.tax x :=
  b.tax_nonneg h hx

theorem Brackets.convexOn_tax_pin {k : ℕ} (b : Brackets k) (h : Monotone b.rate) :
    ConvexOn ℝ (Ici 0) b.tax :=
  b.convexOn_tax h

theorem Brackets.averageRate_tax_threshold_le_rate_succ_pin {k : ℕ} (b : Brackets k)
    (h : Monotone b.rate) (j : Fin k) : averageRate b.tax (b.threshold j) ≤ b.rate j.succ :=
  b.averageRate_tax_threshold_le_rate_succ h j

theorem Brackets.hasDerivAt_tax_pin {k : ℕ} (b : Brackets k) (j : Fin (k + 1)) {x : ℝ}
    (hx : ∀ i : Fin k, i.castSucc < j → b.threshold i < x)
    (hx' : ∀ i : Fin k, j ≤ i.castSucc → x < b.threshold i) :
    HasDerivAt b.tax (b.rate j) x :=
  b.hasDerivAt_tax j hx hx'

theorem Brackets.hasDerivWithinAt_tax_Iic_pin {k : ℕ} (b : Brackets k) (j : Fin k) :
    HasDerivWithinAt b.tax (b.rate j.castSucc) (Iic (b.threshold j)) (b.threshold j) :=
  b.hasDerivWithinAt_tax_Iic j

theorem Brackets.hasDerivWithinAt_tax_Ici_pin {k : ℕ} (b : Brackets k) (j : Fin k) :
    HasDerivWithinAt b.tax (b.rate j.succ) (Ici (b.threshold j)) (b.threshold j) :=
  b.hasDerivWithinAt_tax_Ici j

theorem Brackets.hasDerivAt_tax_threshold_pin {k : ℕ} (b : Brackets k) (j : Fin k)
    (h : b.rate j.castSucc = b.rate j.succ) :
    HasDerivAt b.tax (b.rate j.succ) (b.threshold j) :=
  b.hasDerivAt_tax_threshold j h

#print axioms sum_tax_le_tax_sum
#print axioms Brackets.tax_sub_tax_lt
#print axioms Brackets.hasDerivAt_tax_threshold

end MathEconLibTest.Taxation.Schedule

end
