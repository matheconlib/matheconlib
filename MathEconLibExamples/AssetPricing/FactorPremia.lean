/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering factor premia from no asymptotic arbitrage

The assets are zero-cost excess payoffs. Every finite signed position is admissible.
The same expected returns and loadings apply across all finite submarkets. Risk
is represented by a nonnegative variance function, bounded above on neutral trades.

Extend the mean on neutral positions by Hahn–Banach. The remainder is in the span
of the exposure functionals. Its coefficients give one premium vector for the
entire menu. Redundant factors do not require a choice of inverse.

See Ross (1976), *The Arbitrage Theory of Capital Asset Pricing*, and Huberman
(1982), *A Simple Approach to Arbitrage Pricing Theory*, doi:10.1016/0022-0531(82)90098-9.
-/

@[expose] public section

namespace MathEconLibExamples.FactorPremia

open Filter Topology

/-- A finite signed portfolio from a countable asset menu. -/
abbrev Position := ℕ →₀ ℝ

/-- Total squared position size. -/
noncomputable def sizeSq (w : Position) : ℝ := w.sum fun _ x ↦ x ^ 2

private lemma expand (w : Position) {s : Finset ℕ} (h : w.support ⊆ s) :
    sizeSq w = ∑ i ∈ s, w i ^ 2 :=
  w.sum_of_support_subset h _ (by simp)

private lemma size_nonneg (w : Position) : 0 ≤ sizeSq w := by
  rw [expand w (Finset.Subset.refl _)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma scale (c : ℝ) (w : Position) :
    sizeSq (c • w) = c ^ 2 * sizeSq w := by
  rw [expand (c • w) Finsupp.support_smul, expand w (Finset.Subset.refl _)]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma triangle (w v : Position) :
    √(sizeSq (w + v)) ≤ √(sizeSq w) + √(sizeSq v) := by
  let s := w.support ∪ v.support
  have h : sizeSq (w + v) = sizeSq w + sizeSq v + 2 * ∑ i ∈ s, w i * v i := by
    rw [expand _ Finsupp.support_add, expand w (Finset.subset_union_left (s₂ := v.support)),
      expand v (Finset.subset_union_right (s₁ := w.support))]
    simp only [s, Finsupp.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hc := Real.sum_mul_le_sqrt_mul_sqrt s w v
  rw [← expand w (show w.support ⊆ s from Finset.subset_union_left),
    ← expand v (show v.support ⊆ s from Finset.subset_union_right)] at hc
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [h, add_sq, Real.sq_sqrt (size_nonneg w), Real.sq_sqrt (size_nonneg v)]
  linarith

variable {K : Type*} [Fintype K] (μ : ℕ → ℝ) (β : ℕ → K → ℝ)

/-- Expected gain from a portfolio of excess payoffs. -/
noncomputable def gain : Position →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ μ

/-- Factor-neutral positions have zero aggregate loading on every factor. -/
def Neutral (w : Position) : Prop := ∀ k, gain (fun i ↦ β i k) w = 0

/-- Pricing error relative to a single vector shared by all assets. -/
noncomputable def error (q : K → ℝ) (i : ℕ) : ℝ := μ i - ∑ k, q k * β i k

omit [Fintype K] in
private theorem extend_mean {C : ℝ}
    (h : ∀ w, Neutral β w → gain μ w ^ 2 ≤ C * sizeSq w) :
    ∃ g : Position →ₗ[ℝ] ℝ, (∀ w, Neutral β w → g w = gain μ w) ∧
      ∀ w, g w ≤ √C * √(sizeSq w) := by
  let N := ⨅ k, LinearMap.ker (gain fun i ↦ β i k)
  have hn (w : Position) : w ∈ N ↔ Neutral β w := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, Neutral]
  obtain ⟨g, hg, hb⟩ := exists_extension_of_le_sublinear ((gain μ).toPMap N)
    (fun w ↦ √C * √(sizeSq w)) (by
      intro c hc w
      rw [scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
      ring) (by
      intro x y
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (triangle x y) (Real.sqrt_nonneg _)) (by
      intro x
      have hx := Real.le_sqrt_of_sq_le (h x (by exact (hn x).mp x.property))
      rw [Real.sqrt_mul' _ (size_nonneg _)] at hx
      exact hx)
  exact ⟨g, fun w hw ↦ hg ⟨w, (hn w).mpr hw⟩, hb⟩

private lemma error_map (q : K → ℝ) :
    gain (error μ β q) = gain μ - ∑ k, q k • gain (fun i ↦ β i k) := by
  apply Finsupp.lhom_ext
  intro i x
  simp only [gain, Finsupp.linearCombination_single, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, error, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private lemma gain_sum (w : Position) {s : Finset ℕ} (h : w.support ⊆ s) :
    gain μ w = ∑ i ∈ s, w i * μ i := by
  rw [gain, Finsupp.linearCombination_apply, w.sum_of_support_subset h _ (by simp)]
  simp only [smul_eq_mul]

private lemma series_bound (a : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w, gain a w ≤ √C * √(sizeSq w)) :
    Summable (fun i ↦ a i ^ 2) ∧ (∑' i, a i ^ 2) ≤ C := by
  have hf (s : Finset ℕ) : ∑ i ∈ s, a i ^ 2 ≤ C := by
    let w := Finsupp.onFinset s (fun i ↦ if i ∈ s then a i else 0)
      (by intro i hi; by_contra hn; simp [hn] at hi)
    have hs : w.support ⊆ s := Finsupp.support_onFinset_subset
    have hw (i : ℕ) (hi : i ∈ s) : w i = a i := ite_eq_left hi
    have he : gain a w = sizeSq w := by
      rw [gain_sum _ _ hs, expand _ hs]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi, sq]
    have ht : sizeSq w = ∑ i ∈ s, a i ^ 2 := by
      rw [expand _ hs]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi]
    rw [← ht]
    rcases le_or_gt (sizeSq w) 0 with hz | hz
    · exact hz.trans hc
    have hb := h w
    rw [he] at hb
    apply (Real.sqrt_le_sqrt_iff hc).mp
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hz)
    rwa [← sq, Real.sq_sqrt hz.le]
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) hf,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hf⟩

/-- Exact dual certificate. The same squared error budget works on the entire asset
menu precisely when it controls squared expected gains on all neutral portfolios. -/
theorem premium_iff {C : ℝ} (hc : 0 ≤ C) :
    (∃ q : K → ℝ, Summable (fun i ↦ error μ β q i ^ 2) ∧
      (∑' i, error μ β q i ^ 2) ≤ C) ↔
    ∀ w, Neutral β w → gain μ w ^ 2 ≤ C * sizeSq w := by
  constructor
  · rintro ⟨q, hs, ht⟩ w hw
    unfold Neutral at hw
    have he : gain (error μ β q) w = gain μ w := by
      rw [error_map, LinearMap.sub_apply, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, hw, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [← he, gain_sum _ _ (Finset.Subset.refl _), mul_comm C]
    exact (Finset.sum_mul_sq_le_sq_mul_sq w.support w (error μ β q)).trans
      (mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)).trans ht)
        (size_nonneg w))
  · intro h
    obtain ⟨g, he, hb⟩ := extend_mean μ β h
    let L := fun k ↦ gain (fun i ↦ β i k)
    have hk : ⨅ k, LinearMap.ker (L k) ≤ LinearMap.ker (gain μ - g) := by
      intro w hw
      have hn : Neutral β w := by
        simpa only [Submodule.mem_iInf, LinearMap.mem_ker, L, Neutral] using hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, he w hn, sub_self]
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hk)
    refine ⟨q, series_bound _ hc ?_⟩
    rw [error_map, show ∑ k, q k • gain (fun i ↦ β i k) = gain μ - g from hq,
      sub_sub_cancel]
    exact hb

variable (risk : Position → ℝ)

/-- No sequence of factor-neutral, zero-cost trades earns one in expectation
while its variance goes to zero. All positions here are in excess payoffs. -/
def NoAsymptoticArbitrage : Prop :=
  ¬ ∃ w : ℕ → Position, (∀ n, Neutral β (w n)) ∧ (∀ n, gain μ (w n) = 1) ∧
    Tendsto (fun n ↦ risk (w n)) atTop (𝓝 0)

omit [Fintype K] in
/-- Excluding asymptotic arbitrage gives a positive lower bound on the variance
of every neutral position earning one, even if the infimum is not attained. -/
theorem risk_floor (hr : ∀ w, 0 ≤ risk w) (hna : NoAsymptoticArbitrage μ β risk) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, Neutral β w → gain μ w = 1 → δ ≤ risk w := by
  by_contra! h
  have hex (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  choose w hw hg hv using hex
  exact hna ⟨w, hw, hg, squeeze_zero (fun n ↦ hr (w n)) (fun n ↦ (hv n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- A neutral variance cap B and a unit-gain risk floor δ give the explicit
squared error budget B / δ. No normalization of a zero gain is needed. -/
theorem premium_of_floor {B δ : ℝ} (hb : 0 ≤ B) (hd : 0 < δ)
    (cap : ∀ w, Neutral β w → risk w ≤ B * sizeSq w)
    (floorRisk : ∀ w, Neutral β w → gain μ w = 1 → δ ≤ risk w) :
    ∃ q : K → ℝ, Summable (fun i ↦ error μ β q i ^ 2) ∧
      (∑' i, error μ β q i ^ 2) ≤ B / δ := by
  apply (premium_iff μ β (div_nonneg hb hd.le)).mpr
  intro w hw
  by_cases hz : gain μ w = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (div_nonneg hb hd.le) (size_nonneg w)
  have hn : Neutral β ((gain μ w)⁻¹ • w) := by
    intro k
    rw [map_smul, hw k, smul_zero]
  have hg : gain μ ((gain μ w)⁻¹ • w) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have h := (floorRisk _ hn hg).trans (cap _ hn)
  rw [scale, inv_pow, mul_comm ((gain μ w ^ 2)⁻¹), ← mul_assoc, ← div_eq_mul_inv] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
  exact (le_div_iff₀ (sq_pos_of_ne_zero hz)).mp h

/-- Approximate APT. A single vector prices the whole asset menu up to a
square-summable error. The variance cap is needed only on neutral positions. -/
theorem exists_premium {B : ℝ} (hb : 0 ≤ B) (hr : ∀ w, 0 ≤ risk w)
    (cap : ∀ w, Neutral β w → risk w ≤ B * sizeSq w)
    (hna : NoAsymptoticArbitrage μ β risk) :
    ∃ q : K → ℝ, Summable fun i ↦ error μ β q i ^ 2 := by
  obtain ⟨δ, hd, hf⟩ := risk_floor μ β risk hr hna
  obtain ⟨q, hs, _⟩ := premium_of_floor μ β risk hb hd cap hf
  exact ⟨q, hs⟩

/-- Predicate for minimizing squared error among all vectors with
summable squared errors. The summability guard prevents a divergent series
from appearing to have zero cost under the totalized sum convention. -/
def IsBest (q : K → ℝ) : Prop :=
  Summable (fun i ↦ error μ β q i ^ 2) ∧
  ∀ v : K → ℝ, Summable (fun i ↦ error μ β v i ^ 2) →
    (∑' i, error μ β q i ^ 2) ≤ ∑' i, error μ β v i ^ 2

/-- The infimum is attained, even for a singular family of exposures. -/
theorem exists_best (h : ∃ q : K → ℝ, Summable fun i ↦ error μ β q i ^ 2) :
    ∃ q, IsBest μ β q := by
  let D : Set ℝ := {C | 0 ≤ C ∧ ∀ w, Neutral β w → gain μ w ^ 2 ≤ C * sizeSq w}
  have mem (q : K → ℝ) (hs : Summable fun i ↦ error μ β q i ^ 2) :
      (∑' i, error μ β q i ^ 2) ∈ D := by
    have hn : 0 ≤ ∑' i, error μ β q i ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    exact ⟨hn, (premium_iff μ β hn).mp ⟨q, hs, le_rfl⟩⟩
  obtain ⟨v, hv⟩ := h
  have hd : D.Nonempty := ⟨_, mem v hv⟩
  have hl : 0 ∈ lowerBounds D := fun _ hc ↦ hc.1
  have hi : 0 ≤ sInf D := le_csInf hd hl
  have hb : ∀ w, Neutral β w → gain μ w ^ 2 ≤ sInf D * sizeSq w := by
    intro w hw
    rcases (size_nonneg w).eq_or_lt with hz | hz
    · have ht := (mem v hv).2 w hw
      rw [← hz, mul_zero] at ht ⊢
      exact ht
    apply (div_le_iff₀ hz).mp
    exact le_csInf hd fun _ hc ↦ (div_le_iff₀ hz).mpr (hc.2 w hw)
  obtain ⟨q, hs, he⟩ := (premium_iff μ β hi).mpr hb
  exact ⟨q, hs, fun t ht ↦ he.trans (csInf_le ⟨0, hl⟩ (mem t ht))⟩

/-- Select a minimum-error premium vector from the no-arbitrage hypotheses.
This classical selection makes no uniqueness or computability claim. -/
noncomputable def premium {B : ℝ} (hb : 0 ≤ B) (hr : ∀ w, 0 ≤ risk w)
    (cap : ∀ w, Neutral β w → risk w ≤ B * sizeSq w)
    (hna : NoAsymptoticArbitrage μ β risk) : K → ℝ :=
  (exists_best μ β (exists_premium μ β risk hb hr cap hna)).choose

/-- The selected vector has square-summable errors and minimizes their sum of squares. -/
theorem premium_isBest {B : ℝ} (hb : 0 ≤ B) (hr : ∀ w, 0 ≤ risk w)
    (cap : ∀ w, Neutral β w → risk w ≤ B * sizeSq w)
    (hna : NoAsymptoticArbitrage μ β risk) :
    IsBest μ β (premium μ β risk hb hr cap hna) :=
  (exists_best μ β (exists_premium μ β risk hb hr cap hna)).choose_spec

end MathEconLibExamples.FactorPremia
