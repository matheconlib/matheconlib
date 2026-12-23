/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MergerWelfare
public import MathEconLibExamples.Econometrics.QuantalPricing.ProfitTier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Welfare under increasingly precise joint pricing

Hold the joint profit table fixed. The benchmark B can come from any selected
pre-merger equilibrium. A strict gain at high precision is decided by the
highest profit level whose aggregate consumer-surplus contrast is nonzero.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

open Filter

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A finite inequality before computing the normalization. Precision is inverse noise. -/
theorem exact_gain_iff (π W : A → ℝ) (B t : ℝ) :
    B < average (response t⁻¹ π) W ↔
      0 < ∑ a, (W a - B) * Real.exp (t * π a) := by
  have he (a : A) : π a / t⁻¹ = t * π a := by rw [div_inv_eq_mul, mul_comm]
  have hd := denominator_pos t⁻¹ π
  simp only [he] at hd
  simp only [average, response, he, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [lt_div_iff₀ hd, Finset.mul_sum]
  have hf (a : A) : (W a - B) * Real.exp (t * π a) =
      Real.exp (t * π a) * W a - B * Real.exp (t * π a) := by ring
  simp_rw [hf, Finset.sum_sub_distrib, sub_pos]

/-- Exact criterion including ties. Complete cancellation on a level passes
the decision to the next lower level. If all cancel, strict gain is impossible. -/
theorem eventual_gain_iff (π W : A → ℝ) (B : ℝ) :
    (∀ᶠ t : ℝ in atTop, B < average (response t⁻¹ π) W) ↔
      ∃ r, 0 < profitTierCoefficient π (fun a ↦ W a - B) r ∧
        ∀ q, r < q → profitTierCoefficient π (fun a ↦ W a - B) q = 0 := by
  simp_rw [exact_gain_iff]
  exact eventually_exponentialSum_pos_iff _ _

/-- Higher precision helps when profit weakly ranks all surplus-improving
pairs the same way, with at least one strict comparison. -/
theorem precision_gain (π W : A → ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hστ : τ < σ)
    (align : ∀ a b, W b < W a → π b ≤ π a)
    (strict : ∃ a b, W b < W a ∧ π b < π a) :
    average (response σ π) W < average (response τ π) W := by
  obtain ⟨a, b, hw, hp⟩ := strict
  apply gain_of_scaled_gaps
  · intro i j h
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (align i j h)) hτ hστ.le
  · exact ⟨a, b, hw, div_lt_div_of_pos_left (sub_pos.mpr hp) hτ hστ⟩

/-- Break-even noise is unique whenever expected welfare is strictly decreasing
in noise and a high- and a low-noise regime bracket the benchmark. -/
theorem cutoff (π W : A → ℝ) (B : ℝ) {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    (hs : ∀ x y : ℝ, 0 < x → x < y →
      average (response y π) W < average (response x π) W)
    (hlo : B < average (response l π) W)
    (hhi : average (response u π) W < B) :
    ∃ c ∈ Set.Ioo l u, average (response c π) W = B ∧
      ∀ τ : ℝ, 0 < τ →
        (B < average (response τ π) W ↔ τ < c) ∧
        (average (response τ π) W < B ↔ c < τ) := by
  have hn (τ : ℝ) (h : τ ∈ Set.Icc l u) : τ ≠ 0 := (hl.trans_le h.1).ne'
  have hd (τ : ℝ) : (∑ b, Real.exp (π b / τ)) ≠ 0 := (denominator_pos τ π).ne'
  have hc : ContinuousOn (fun x ↦ average (response x π) W) (Set.Icc l u) := by
    unfold average response
    have ha (a : A) : ContinuousOn (fun τ : ℝ ↦ Real.exp (π a / τ)) (Set.Icc l u) :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := π a)).div continuousOn_id hn)
    refine continuousOn_finsetSum _ fun a _ ↦ ContinuousOn.mul ?_ continuousOn_const
    exact (ha a).div (continuousOn_finsetSum _ fun b _ ↦ ha b) (fun x _ ↦ hd x)
  obtain ⟨c, hci, he⟩ := intermediate_value_Icc' hlu.le hc (show B ∈
    Set.Icc (average (response u π) W) (average (response l π) W) from ⟨hhi.le, hlo.le⟩)
  change average (response c π) W = B at he
  have hcl : l < c := hci.1.lt_of_ne (by rintro rfl; exact hlo.ne he.symm)
  have hcu : c < u := hci.2.lt_of_ne (by rintro rfl; exact hhi.ne he)
  refine ⟨c, ⟨hcl, hcu⟩, he, ?_⟩
  intro τ hτ
  have hcp := hl.trans hcl
  rw [← he]
  rcases lt_trichotomy τ c with h | h | h
  · have h1 := hs τ c hτ h
    simp [h, h1, h.not_gt, h1.not_gt]
  · simp [h]
  · have h1 := hs c τ hcp h
    simp [h, h1, h.not_gt, h1.not_gt]

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
