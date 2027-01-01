/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A revealed-preference test for one price cut

Normalize the focal option's utility to zero. The index set `K` contains
all other options, including nonpurchase. A common increase `log r` of the
focal utility subtracts `log r` from all rival utilities in this normalization.
The distribution of their baseline utilities is unrestricted and stable.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

open MeasureTheory

section Shares

variable {J T : Type*} [Fintype J]

/-- A type's choice probability for a rival, with the focal good normalized to zero. -/
noncomputable def typeChoice (v : T → J → ℝ) (δ : J → ℝ) (t : T) (j : J) : ℝ :=
  Real.exp (δ j + v t j) / (1 + ∑ k, Real.exp (δ k + v t k))

private lemma typeChoice_den_pos (v : T → J → ℝ) (δ : J → ℝ) (t : T) :
    0 < 1 + ∑ k, Real.exp (δ k + v t k) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Finite utilities give every rival strictly positive choice probability. -/
lemma typeChoice_pos (v : T → J → ℝ) (δ : J → ℝ) (t : T) (j : J) :
    0 < typeChoice v δ t j :=
  div_pos (Real.exp_pos _) (typeChoice_den_pos v δ t)

/-- The reference good also has strictly positive probability. -/
lemma typeChoice_sum_lt_one (v : T → J → ℝ) (δ : J → ℝ) (t : T) :
    ∑ j, typeChoice v δ t j < 1 := by
  simp only [typeChoice, ← Finset.sum_div]
  apply (div_lt_one (typeChoice_den_pos v δ t)).mpr
  linarith

/-- Choice probabilities are uniformly bounded. -/
lemma typeChoice_le_one (v : T → J → ℝ) (δ : J → ℝ) (t : T) (j : J) :
    typeChoice v δ t j ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ (typeChoice_pos v δ t i).le)
    (Finset.mem_univ j)).trans (typeChoice_sum_lt_one v δ t).le

variable [MeasurableSpace T]

/-- Measurable tastes give measurable choice probabilities. -/
lemma typeChoice_aemeasurable (μ : Measure T) (v : T → J → ℝ)
    (hv : ∀ i, AEMeasurable (fun t ↦ v t i) μ) (δ : J → ℝ) (j : J) :
    AEMeasurable (fun t ↦ typeChoice v δ t j) μ := by
  have hm (i : J) : AEMeasurable (fun t ↦ Real.exp (δ i + v t i)) μ :=
    (aemeasurable_const.add (hv i)).exp
  exact (hm j).div (aemeasurable_const.add
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i))

/-- The mixed-logit share integrates the conditional probability over one population. -/
noncomputable def blpShare (μ : Measure T) (v : T → J → ℝ) (δ : J → ℝ) (j : J) : ℝ :=
  ∫ t, typeChoice v δ t j ∂μ

/-- A finite mixing measure suffices. Taste shifters need no finite moments. -/
theorem blpShare_integrable (μ : Measure T) [IsFiniteMeasure μ]
    (v : T → J → ℝ) (hv : ∀ j, AEMeasurable (fun t ↦ v t j) μ)
    (δ : J → ℝ) (j : J) : Integrable (fun t ↦ typeChoice v δ t j) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (typeChoice_aemeasurable μ v hv δ j).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_pos (typeChoice_pos v δ t j)]
  exact typeChoice_le_one v δ t j

end Shares

universe u
variable {K : Type u} [Fintype K]

/-- The implied mean of the new total rival probability, conditioning on
an initial choice of rival `k`. Only market shares and the candidate enter. -/
noncomputable def priceCutMean (s t : K → ℝ) (r : ℝ) (k : K) : ℝ :=
  (r * t k - s k) / ((r - 1) * s k)

/-- One scalar restriction across rivals, with the finite-utility endpoint rule. -/
def PriceCutTest (s t : K → ℝ) (r : ℝ) : Prop :=
  let m := priceCutMean s t r
  let B := r - (r - 1) * ∑ k, s k
  (∀ k, 0 < m k ∧ m k < 1) ∧
    ((∑ k, s k / m k) < B ∨ ((∑ k, s k / m k) = B ∧ ∀ i j, m i = m j))

/-- One common distribution of baseline utilities explains both price regimes. -/
def HasPriceCutFit (s t : K → ℝ) (r : ℝ) : Prop :=
  ∃ (T : Type u) (_ : MeasurableSpace T) (μ : Measure T), IsProbabilityMeasure μ ∧
    ∃ v : T → K → ℝ, (∀ k, AEMeasurable (fun i ↦ v i k) μ) ∧
      blpShare μ v 0 = s ∧ blpShare μ v (fun _ ↦ -Real.log r) = t

omit [Fintype K] in
/-- Undo the observable change of variables. -/
theorem priceCutMean_spec {s t : K → ℝ} {r : ℝ} (hr : 1 < r)
    (hs : ∀ k, 0 < s k) (k : K) :
    (s k + (r - 1) * (s k * priceCutMean s t r k)) / r = t k := by
  unfold priceCutMean
  have hr0 : 0 < r := by linarith
  have hp := hs k
  have hm := sub_pos.mpr hr
  field_simp
  ring

/-- At every baseline type, post-cut rival probabilities are a common
multiple of the initial probabilities. -/
theorem typeChoice_priceCut {T : Type*} (v : T → K → ℝ) (i : T) {r : ℝ}
    (hr : 0 < r) (k : K) :
    typeChoice v (fun _ ↦ -Real.log r) i k =
      Real.exp (v i k) / (r + ∑ j, Real.exp (v i j)) := by
  simp only [typeChoice, Real.exp_add, Real.exp_neg, Real.exp_log hr, ← Finset.mul_sum]
  have h : 0 < r + ∑ j, Real.exp (v i j) :=
    add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rw [show (1 : ℝ) + r⁻¹ * ∑ j, Real.exp (v i j) =
    r⁻¹ * (r + ∑ j, Real.exp (v i j)) by rw [mul_add, inv_mul_cancel₀ hr.ne']]
  exact mul_div_mul_left _ _ (inv_ne_zero hr.ne')

/-- Direct substitution of the normalized total post-cut probability. -/
theorem priceCut_type_response {T : Type*} (v : T → K → ℝ) (i : T) {r : ℝ}
    (hr : 1 < r) (k : K) :
    let p := typeChoice v 0 i
    let q := typeChoice v (fun _ ↦ -Real.log r) i
    r * q k = p k + (r - 1) * (p k * ∑ j, q j) := by
  have hr0 : 0 < r := by linarith
  simp only [typeChoice_priceCut v i hr0, ← Finset.sum_div]
  simp only [typeChoice, Pi.zero_apply, zero_add]
  have ht : 0 ≤ ∑ j, Real.exp (v i j) := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have h0 := add_pos_of_pos_of_nonneg hr0 ht
  have h1 := add_pos_of_pos_of_nonneg zero_lt_one ht
  field_simp
  ring

end MathEconLib.Examples.Econometrics.DemandInversion
