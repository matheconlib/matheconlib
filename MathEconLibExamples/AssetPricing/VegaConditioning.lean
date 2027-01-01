/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sharp conditioning of the total-volatility call curve

For total volatility v > 0, the normalized Black–Scholes vega has shape
L exp(-(v/2 - a/v)^2/2), where a is absolute log moneyness and
L is the smaller of spot and discounted strike divided by sqrt(2π).

We prove the scalar shape bounds and transfer them to an arbitrary differentiable
curve with this derivative. We neither define a new Gaussian CDF nor derive the
stochastic pricing formula. The density cancellation adapter is algebra only.

Classical reference: Black and Scholes (1973), DOI 10.1086/260062.
For the turning point of normalized call vega, see Tehranchi,
Uniform Bounds for Black–Scholes Implied Volatility (2016), Proposition 3.5.
MathFinLib's independent native pricing/vega/implied-volatility development
at 2174b60af4ebe174dd08460004cc83f9ba14a9dc is complementary.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace MathEconLibExamples.AssetPricing.VegaConditioning

/-- Coordinate whose zero is the peak in total-volatility vega. -/
def coordinate (a v : ℝ) : ℝ := v / 2 - a / v

/-- Normalized scalar vega profile. -/
def shape (L a v : ℝ) : ℝ := L * Real.exp (-(coordinate a v) ^ 2 / 2)

theorem shape_pos {L a v : ℝ} (hL : 0 < L) : 0 < shape L a v :=
  mul_pos hL (Real.exp_pos _)

theorem shape_le {L a v : ℝ} (hL : 0 ≤ L) : shape L a v ≤ L := by
  have he : Real.exp (-(coordinate a v) ^ 2 / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (coordinate a v)])
  calc
    shape L a v ≤ L * 1 := mul_le_mul_of_nonneg_left he hL
    _ = L := mul_one L

theorem coordinate_zero_iff {a v : ℝ} (hv : 0 < v) :
    coordinate a v = 0 ↔ v ^ 2 = 2 * a := by
  unfold coordinate
  constructor
  · intro h
    have h' : v / 2 = a / v := sub_eq_zero.mp h
    have h'' := (eq_div_iff hv.ne').mp h'
    nlinarith
  · intro h
    apply sub_eq_zero.mpr
    apply (eq_div_iff hv.ne').mpr
    nlinarith

theorem shape_eq_peak_iff {L a v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    shape L a v = L ↔ v ^ 2 = 2 * a := by
  rw [← coordinate_zero_iff hv]
  constructor
  · intro h
    by_contra hn
    have hs := sq_pos_of_ne_zero hn
    have he : Real.exp (-(coordinate a v) ^ 2 / 2) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hh := mul_lt_mul_of_pos_left he hL
    change L * Real.exp (-(coordinate a v) ^ 2 / 2) = L at h
    rw [mul_one, h] at hh
    exact (lt_irrefl _ hh)
  · intro h
    simp [shape, h]

theorem non_atm_attainment {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ∃! v : ℝ, 0 < v ∧ shape L a v = L := by
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by linarith)
  have hsq : (Real.sqrt (2 * a)) ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt (2 * a), ⟨hs, (shape_eq_peak_iff hL hs).2 hsq⟩, ?_⟩
  intro y hy
  have hy' := (shape_eq_peak_iff hL hy.1).1 hy.2
  rcases lt_trichotomy y (Real.sqrt (2 * a)) with h | h | h
  · nlinarith [mul_pos (sub_pos.mpr h) (add_pos hy.1 hs)]
  · exact h
  · nlinarith [mul_pos (sub_pos.mpr h) (add_pos hy.1 hs)]

theorem atm_strict_bound {L v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    shape L 0 v < L := by
  refine lt_of_le_of_ne (shape_le hL.le) ?_
  intro h
  have hs := (shape_eq_peak_iff hL hv).1 h
  nlinarith

theorem atm_has_limit (L : ℝ) :
    Tendsto (shape L 0) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hc : Continuous (shape L 0) := by
    have he : shape L 0 = fun v : ℝ => L * Real.exp (-(v / 2) ^ 2 / 2) := by
      funext v
      simp [shape, coordinate]
    rw [he]
    fun_prop
  have h : Tendsto (shape L 0) (𝓝[>] (0 : ℝ)) (𝓝 (shape L 0 0)) :=
    hc.continuousAt.continuousWithinAt
  have he : shape L 0 0 = L := by simp [shape, coordinate]
  rw [he] at h
  exact h

theorem shape_least_bound {L a M : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hM : ∀ v : ℝ, 0 < v → shape L a v ≤ M) : L ≤ M := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
    exact le_of_tendsto (atm_has_limit L) (Filter.Eventually.mono hpos fun v hv => hM v hv)
  · obtain ⟨v, hv, _⟩ := non_atm_attainment hL h
    exact hv.2 ▸ hM v hv.1

theorem coordinate_strict {a v w : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hvw : v < w) :
    coordinate a v < coordinate a w := by
  have hw := hv.trans hvw
  have hr : a / w ≤ a / v := (div_le_div_iff₀ hw hv).mpr
    (mul_le_mul_of_nonneg_left hvw.le ha)
  unfold coordinate
  linarith

theorem shape_antitone_sq {L a v w : ℝ} (hL : 0 ≤ L)
    (h : (coordinate a w) ^ 2 ≤ (coordinate a v) ^ 2) :
    shape L a v ≤ shape L a w :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL

theorem increasing_before_peak {L a v w : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hv : 0 < v) (hvw : v < w) (hw : coordinate a w ≤ 0) :
    shape L a v < shape L a w := by
  have hc := coordinate_strict ha hv hvw
  have hs : (coordinate a w) ^ 2 < (coordinate a v) ^ 2 := by
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hc)
      (show coordinate a v + coordinate a w < 0 by linarith)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hL

theorem decreasing_after_peak {L a v w : ℝ} (hL : 0 < L) (ha : 0 ≤ a)
    (hv : 0 < v) (hvw : v < w) (hx : 0 ≤ coordinate a v) :
    shape L a w < shape L a v := by
  have hc := coordinate_strict ha hv hvw
  have hs : (coordinate a v) ^ 2 < (coordinate a w) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hc)
      (show 0 < coordinate a v + coordinate a w by linarith)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hL

theorem bracket_min {L a l u v : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hl : 0 < l)
    (hv : v ∈ Icc l u) : min (shape L a l) (shape L a u) ≤ shape L a v := by
  have hlv : coordinate a l ≤ coordinate a v := by
    rcases eq_or_lt_of_le hv.1 with he | he
    · rw [he]
    · exact (coordinate_strict ha hl he).le
  have hvu : coordinate a v ≤ coordinate a u := by
    rcases eq_or_lt_of_le hv.2 with he | he
    · rw [he]
    · exact (coordinate_strict ha (hl.trans_le hv.1) he).le
  by_cases hs : 0 ≤ coordinate a v
  · have hs' : (coordinate a v) ^ 2 ≤ (coordinate a u) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvu)
        (show 0 ≤ coordinate a u + coordinate a v by linarith)]
    exact (min_le_right _ _).trans (shape_antitone_sq hL hs')
  · have hs' : (coordinate a v) ^ 2 ≤ (coordinate a l) ^ 2 := by
      nlinarith [mul_nonneg
        (show 0 ≤ coordinate a v - coordinate a l by linarith)
        (show 0 ≤ -(coordinate a l + coordinate a v) by linarith)]
    exact (min_le_left _ _).trans (shape_antitone_sq hL hs')

theorem bracket_min_attained {L a l u : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hl : 0 < l) (hlu : l ≤ u) :
    (∀ v ∈ Icc l u, min (shape L a l) (shape L a u) ≤ shape L a v) ∧
      ∃ v ∈ Icc l u, shape L a v = min (shape L a l) (shape L a u) := by
  refine ⟨fun v hv => bracket_min hL ha hl hv, ?_⟩
  rcases le_total (shape L a l) (shape L a u) with h | h
  · exact ⟨l, ⟨le_rfl, hlu⟩, (min_eq_left h).symm⟩
  · exact ⟨u, ⟨hlu, le_rfl⟩, (min_eq_right h).symm⟩

/-- A curve has the specified derivative at every positive total volatility. -/
def HasVegaShape (C : ℝ → ℝ) (L a : ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → HasDerivAt C (shape L a v) v

theorem price_secant {C : ℝ → ℝ} {L a v w : ℝ} (hC : HasVegaShape C L a)
    (hv : 0 < v) (hvw : v < w) :
    ∃ t ∈ Ioo v w, C w - C v = shape L a t * (w - v) := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope C (shape L a) hvw
    (fun x hx => (hC x (hv.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hC x (hv.trans hx.1))
  exact ⟨t, ht, ((eq_div_iff (sub_ne_zero.mpr hvw.ne')).mp hs).symm⟩

theorem price_strict {C : ℝ → ℝ} {L a v w : ℝ} (hC : HasVegaShape C L a)
    (hL : 0 < L) (hv : 0 < v) (hvw : v < w) : C v < C w := by
  obtain ⟨t, _, hs⟩ := price_secant hC hv hvw
  have h := mul_pos (shape_pos (a := a) (v := t) hL) (sub_pos.mpr hvw)
  linarith

theorem price_global_lipschitz {C : ℝ → ℝ} {L a v w : ℝ}
    (hC : HasVegaShape C L a) (hL : 0 < L) (hv : 0 < v) (hw : 0 < w) :
    |C w - C v| ≤ L * |w - v| := by
  have H : ∀ x y : ℝ, 0 < x → x < y → C y - C x ≤ L * (y - x) := by
    intro x y hx hxy
    obtain ⟨t, _, hs⟩ := price_secant hC hx hxy
    rw [hs]
    exact mul_le_mul_of_nonneg_right (shape_le hL.le) (sub_nonneg.mpr hxy.le)
  rcases lt_trichotomy v w with h | h | h
  · rw [abs_of_pos (sub_pos.mpr (price_strict hC hL hv h)), abs_of_pos (sub_pos.mpr h)]
    exact H v w hv h
  · simp [h]
  · rw [abs_sub_comm (C w) (C v), abs_sub_comm w v]
    rw [abs_of_pos (sub_pos.mpr (price_strict hC hL hw h)), abs_of_pos (sub_pos.mpr h)]
    exact H w v hw h

theorem price_global_lipschitz_sharp {C : ℝ → ℝ} {L a M : ℝ}
    (hC : HasVegaShape C L a) (hL : 0 < L) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hlip : ∀ v w : ℝ, 0 < v → 0 < w → |C w - C v| ≤ M * |w - v|) : L ≤ M := by
  apply shape_least_bound hL ha
  intro v hv
  have hpos : ∀ᶠ w : ℝ in 𝓝 v, 0 < w := Ioi_mem_nhds hv
  have hh : ∀ᶠ w in 𝓝 v, ‖C w - C v‖ ≤ M * ‖w - v‖ :=
    Filter.Eventually.mono hpos fun w hw => by
      simpa only [Real.norm_eq_abs] using hlip v w hv hw
  have hn := (hC v hv).le_of_lip' hM hh
  simpa only [Real.norm_eq_abs, abs_of_pos (shape_pos (a := a) (v := v) hL)] using hn

theorem inverse_lower {C : ℝ → ℝ} {L a v w : ℝ} (hC : HasVegaShape C L a)
    (hL : 0 < L) (hv : 0 < v) (hw : 0 < w) :
    |C w - C v| / L ≤ |w - v| := (div_le_iff₀ hL).2 (by
      rw [mul_comm]
      exact price_global_lipschitz hC hL hv hw)

theorem inverse_bracket_upper {C : ℝ → ℝ} {L a l u v w : ℝ}
    (hC : HasVegaShape C L a) (hL : 0 < L) (ha : 0 ≤ a) (hl : 0 < l)
    (hv : v ∈ Icc l u) (hw : w ∈ Icc l u) :
    |w - v| ≤ |C w - C v| / min (shape L a l) (shape L a u) := by
  have hm : 0 < min (shape L a l) (shape L a u) :=
    lt_min (shape_pos hL) (shape_pos hL)
  apply (le_div_iff₀ hm).2
  have H : ∀ x y : ℝ, x ∈ Icc l u → y ∈ Icc l u → x < y →
      (y - x) * min (shape L a l) (shape L a u) ≤ C y - C x := by
    intro x y hx hy hxy
    obtain ⟨t, ht, hs⟩ := price_secant hC (hl.trans_le hx.1) hxy
    rw [hs, mul_comm (y - x)]
    exact mul_le_mul_of_nonneg_right
      (bracket_min hL.le ha hl ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
      (sub_nonneg.mpr hxy.le)
  rcases lt_trichotomy v w with h | h | h
  · rw [abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (price_strict hC hL (hl.trans_le hv.1) h))]
    exact H v w hv hw h
  · simp [h]
  · rw [abs_sub_comm w v, abs_sub_comm (C w) (C v)]
    rw [abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (price_strict hC hL (hl.trans_le hw.1) h))]
    exact H w v hw hv h

/-- Algebraic density cancellation, before multiplication by the common normalizing factor. -/
theorem density_cancel {S k v : ℝ} (hS : 0 < S) (hk : 0 < k) (hv : 0 < v) :
    S * Real.exp (-((Real.log (S / k)) / v + v / 2) ^ 2 / 2) =
      k * Real.exp (-((Real.log (S / k)) / v - v / 2) ^ 2 / 2) := by
  let z := Real.log (S / k)
  have hz : k * Real.exp z = S := by
    dsimp [z]
    rw [Real.exp_log (div_pos hS hk)]
    field_simp
  have he : z + -((z / v + v / 2) ^ 2) / 2 = -((z / v - v / 2) ^ 2) / 2 := by
    field_simp [hv.ne']; ring
  change S * Real.exp (-((z / v + v / 2) ^ 2) / 2) =
    k * Real.exp (-((z / v - v / 2) ^ 2) / 2)
  rw [← hz, mul_assoc, ← Real.exp_add, he]

theorem bs_vega_shape {S k v : ℝ} (hS : 0 < S) (hk : 0 < k) (hv : 0 < v) :
    S * Real.exp (-((Real.log (S / k)) / v + v / 2) ^ 2 / 2) / Real.sqrt (2 * Real.pi) =
      shape (min S k / Real.sqrt (2 * Real.pi)) |Real.log (S / k)| v := by
  by_cases h : S ≤ k
  · have hz := Real.log_nonpos (div_nonneg hS.le hk.le) ((div_le_one hk).2 h)
    rw [min_eq_left h, abs_of_nonpos hz]
    have he : coordinate (-Real.log (S / k)) v = Real.log (S / k) / v + v / 2 := by
      unfold coordinate
      ring
    unfold shape
    rw [he]
    ring
  · have h' : k ≤ S := le_of_not_ge h
    have hz := Real.log_nonneg ((one_le_div hk).2 h')
    rw [density_cancel hS hk hv, min_eq_right h', abs_of_nonneg hz]
    unfold shape coordinate
    have he : (Real.log (S / k) / v - v / 2) ^ 2 = (v / 2 - Real.log (S / k) / v) ^ 2 := by ring
    rw [he]
    ring

end MathEconLibExamples.AssetPricing.VegaConditioning
