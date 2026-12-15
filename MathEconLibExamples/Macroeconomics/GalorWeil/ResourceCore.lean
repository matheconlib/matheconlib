/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ResourceMap
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The conditional resource map

The resource direction of the conditional map at a stationary schooling
and technology pair. The strict subsistence branch is differentiable near
its fixed point. No derivative through the frontier kink is assumed.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil
open Filter Topology

def multiplier (p d : ℝ) := 1 - p * (1 - d) / d

theorem resource_derivative {K p c γ d x : ℝ} (hK : 0 < K) (hx : 0 < x)
    (hd : 0 < d) (hl : d < γ) (he : 1 - c / (K * x ^ p) = d) :
    resource K p c γ d x = x ∧
      HasDerivAt (resource K p c γ d) (multiplier p d) x := by
  have hz := mul_pos hK (Real.rpow_pos_of_pos hx p)
  have hpow := (hasDerivAt_id' x).rpow_const (p:=p) (Or.inl hx.ne')
  have hi : HasDerivAt (fun y : ℝ => K * y ^ p) (p * (K * x ^ p) / x) x := by
    convert hpow.const_mul K using 1
    rw [Real.rpow_sub_one hx.ne']
    ring
  have hm : HasDerivAt (fun y : ℝ => 1 - c / (K * y ^ p)) (p * (1 - d) / x) x := by
    have heq : c = (1 - d) * (K * x ^ p) := (div_eq_iff hz.ne').mp (by linarith)
    convert (hasDerivAt_const x (1 : ℝ)).sub
      ((hasDerivAt_const x c).div hi hz.ne') using 1
    rw [heq]
    field_simp
    ring
  have hm' : HasDerivAt (fun y : ℝ => min γ (1 - c / (K * y ^ p))) (p * (1 - d) / x) x := by
    apply hm.congr_of_eventuallyEq
    filter_upwards [hm.continuousAt.eventually (gt_mem_nhds (he.trans_lt hl))] with y hy
    exact min_eq_right (le_of_lt hy)
  constructor
  · rw [resource, he, min_eq_right hl.le, div_self hd.ne',one_mul]
  · have HH := ((hasDerivAt_const x d).div hm' (by rw [he, min_eq_right hl.le]; exact hd.ne')).mul
      (hasDerivAt_id' x)
    convert HH using 1
    all_goals try rfl
    simp only [Pi.div_apply, he, min_eq_right hl.le, multiplier]
    field_simp
    ring

/-- The neutral multiplier −1 is recorded separately. -/
theorem stability_threshold {p d : ℝ} (hp : 0 < p) (hd : 0 < d) (h1 : d < 1) :
    (|multiplier p d| < 1 ↔ p / (2 + p) < d) ∧
    (multiplier p d < -1 ↔ d < p / (2 + p)) ∧
    (multiplier p d = -1 ↔ d = p / (2 + p)) ∧
    (multiplier p d < 0 ↔ d < p / (1 + p)) := by
  have hs : 0 < p * (1 - d) / d := div_pos (mul_pos hp (by linarith)) hd
  have h2 : 0 < 2 + p := by linarith
  have ha : 0 < 1 + p := by linarith
  unfold multiplier
  rw [abs_lt, and_iff_left (by linarith : 1 - p * (1 - d) / d < 1), div_lt_iff₀ h2,
    lt_div_iff₀ h2, eq_div_iff h2.ne',lt_div_iff₀ ha]
  have hmul := div_mul_cancel₀ (p * (1 - d)) hd.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    constructor <;> intro h <;> nlinarith

theorem slope_attractor {f : ℝ → ℝ} {x a : ℝ} (hf : f x = x)
    (hd : HasDerivAt f a x) (ha : |a| < 1) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < 1 ∧
      ∀ y, |y - x| < δ → ∀ t : ℕ, |f^[t] y - x| ≤ r ^ t * |y - x| := by
  let r := (1+|a|) / 2
  have h1 : r < 1 := by unfold r; linarith
  have hr : |a| < r := by unfold r; linarith
  have hr0 := (abs_nonneg _).trans_lt hr
  have hnear : ∀ᶠ y in 𝓝[≠] x, |slope f x y| < r :=
    hd.tendsto_slope.abs.eventually (gt_mem_nhds hr)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  have bound (y : ℝ) (hy : |y - x| < δ) : |f y - x| ≤ r*|y - x| := by
    by_cases he : y=x
    · simp [he, hf]
    have h := hb (y:=y) (by rwa [Real.dist_eq]) he
    rw [slope_def_field, hf, abs_div] at h
    exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))).mp h).le
  refine ⟨δ, r, hδ, hr0, h1, ?_⟩
  intro y hy t
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow := pow_le_one₀ hr0.le h1.le (n:=t)
    have hball := lt_of_le_of_lt (ih.trans
      (mul_le_of_le_one_left (abs_nonneg _) hpow)) hy
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (bound _ hball).trans (mul_le_mul_of_nonneg_left ih hr0.le)

theorem slope_repeller {f : ℝ → ℝ} {x a : ℝ} (hf : f x = x)
    (hd : HasDerivAt f a x) (ha : a < -1) :
    ∃ δ r : ℝ, 0 < δ ∧ 1 < r ∧ ∀ y, 0 < |y - x| → |y - x| < δ →
      r*|y - x| < |f y - x| ∧ (f y - x) * (y - x) < 0 := by
  let r := (1 - a) / 2
  have hr : 1 < r := by unfold r; linarith
  have ht : a < -r := by unfold r; linarith
  have hnear : ∀ᶠ y in 𝓝[≠] x, slope f x y < -r :=
    hd.tendsto_slope.eventually (gt_mem_nhds ht)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  refine ⟨δ, r, hδ, hr, ?_⟩
  intro y hy h
  have hn := sub_ne_zero.mp (abs_pos.mp hy)
  have hs := hb (y:=y) (by rwa [Real.dist_eq]) hn
  rw [slope_def_field, hf] at hs
  have hn' : (f y - x) / (y - x) < 0 := by linarith
  constructor
  · apply (lt_div_iff₀ hy).mp
    rw [← abs_div, abs_of_neg hn']
    linarith
  · have hmul := mul_neg_of_neg_of_pos hn' (sq_pos_of_ne_zero (abs_pos.mp hy))
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (abs_pos.mp hy)] at hmul
    exact hmul

end MathEconLibExamples.Macroeconomics.GalorWeil
end
