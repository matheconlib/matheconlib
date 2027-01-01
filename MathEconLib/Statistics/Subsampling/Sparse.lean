/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Blocks
public import MathEconLib.Statistics.Subsampling.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Count control for sparsely dependent block designs

A finite score array need not enumerate all subsamples. Pairwise independence
outside a relation, together with a vanishing fraction of related ordered pairs,
controls its empirical strict lower tails. The reference law may upper-bound
each block's strict CDF; equality of block distributions is unnecessary.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace MathEconLib.Statistics.Subsampling

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sparse dependence relation controls the upper tail of the strict empirical
CDF. Every block's strict lower-tail probability may be bounded separately. -/
theorem sparse_tail_bound {κ : Type*} [Fintype κ] [Nonempty κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → κ → ℝ)
    (R : κ → κ → Prop) (hY : ∀ i, Measurable (fun ω => Y ω i))
    (hind : ∀ i j, ¬ R i j → IndepFun (fun ω => Y ω i) (fun ω => Y ω j) μ)
    {c t δ : ℝ} (hδ : 0 < δ)
    (hprob : ∀ i, μ.real {ω | Y ω i < c} ≤ t - δ) :
    μ.real {ω | t ≤ Quantile.below (Y ω) c} ≤ Oracle.overlapFraction R / δ ^ 2 := by
  classical
  let W : κ → Ω → ℝ := fun i ω => if Y ω i < c then 1 else 0
  let G : Ω → ℝ := fun ω => (∑ i, W i ω) / Fintype.card κ
  have hW : ∀ i, MemLp (W i) 2 μ := fun i =>
    (Oracle.indicator_moments μ {ω | Y ω i < c}
      (measurableSet_lt (hY i) measurable_const)).1
  have hv : ∀ i, variance (W i) μ ≤ 1 := fun i =>
    (Oracle.indicator_moments μ {ω | Y ω i < c}
      (measurableSet_lt (hY i) measurable_const)).2
  have hzero : ∀ i j, ¬ R i j → covariance (W i) (W j) μ = 0 := by
    intro i j hij
    have hstep : Measurable (fun x : ℝ => if x < c then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    exact ((hind i j hij).comp hstep hstep).covariance_eq_zero (hW i) (hW j)
  have hV : variance G μ ≤ Oracle.overlapFraction R :=
    Oracle.variance_average_le_overlap μ W R hW hzero
      (fun i j _ => Blocks.covariance_le_of_variance_le μ (hW i) (hW j) (hv i) (hv j))
  have hLp : MemLp G 2 μ := by
    simpa only [G, div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hW i)).mul_const
        ((Fintype.card κ : ℝ)⁻¹)
  have hmean : (∫ ω, G ω ∂μ) ≤ t - δ := by
    dsimp [G]
    rw [integral_div, integral_finsetSum _ (fun i _ => (hW i).integrable (by norm_num))]
    have hsum : (∑ i, ∫ ω, W i ω ∂μ) ≤ ∑ _i : κ, (t - δ) := by
      apply Finset.sum_le_sum
      intro i _
      have heq : (∫ ω, W i ω ∂μ) = μ.real {ω | Y ω i < c} :=
        integral_indicator_one (measurableSet_lt (hY i) measurable_const)
      rw [heq]
      exact hprob i
    have hcard : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Fintype.card κ))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ (t - δ) hcard] using hh
  have hsub : {ω | t ≤ Quantile.below (Y ω) c} ⊆
      {ω | δ ≤ |G ω - ∫ u, G u ∂μ|} := by
    intro ω hω
    change t ≤ G ω at hω
    change δ ≤ |G ω - ∫ u, G u ∂μ|
    have hh := le_abs_self (G ω - ∫ u, G u ∂μ)
    linarith
  exact (measureReal_mono hsub).trans ((Oracle.real_chebyshev μ hLp hδ).trans
    (div_le_div_of_nonneg_right hV (sq_nonneg δ)))

/-- Sparse pair dependence and a common upper reference CDF supply the count
control premise of `transfer`, for any eventually nonempty finite design. -/
theorem controlsCounts_of_sparse {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : (n : ℕ) → Ω → ι n → ℝ) (B : ℕ → ProbabilityMeasure ℝ)
    (R : (n : ℕ) → ι n → ι n → Prop)
    (hmeas : ∀ n i, Measurable (fun ω => Y n ω i))
    (hind : ∀ n i j, ¬ R n i j →
      IndepFun (fun ω => Y n ω i) (fun ω => Y n ω j) μ)
    (hne : ∀ᶠ n in atTop, Nonempty (ι n))
    (hdom : ∀ c : ℝ, ∀ᶠ n in atTop, ∀ i,
      μ.real {ω | Y n ω i < c} ≤ (B n : Measure ℝ).real (Set.Iio c))
    (hsparse : Tendsto (fun n => Oracle.overlapFraction (R n)) atTop (𝓝 0)) :
    ControlsCounts μ Y B := by
  intro c t δ hδ hlo
  have hlim : Tendsto (fun n => Oracle.overlapFraction (R n) / δ ^ 2) atTop (𝓝 0) := by
    simpa using hsparse.div_const (δ ^ 2)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun _ => hr.trans_le measureReal_nonneg)
  · intro ε hε
    filter_upwards [hne, hdom c, hlo, hlim.eventually (gt_mem_nhds hε)]
      with n hn hd hl hs
    let _ := hn
    exact (sparse_tail_bound μ (Y n) (R n) (hmeas n) (hind n) hδ
      (fun i => (hd i).trans hl)).trans_lt hs

/-- Pairwise independent designs satisfy count control when their number of
blocks tends to infinity. Full joint independence is unnecessary. -/
theorem controlsCounts_of_pairwise_independent {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : (n : ℕ) → Ω → ι n → ℝ) (B : ℕ → ProbabilityMeasure ℝ)
    (hmeas : ∀ n i, Measurable (fun ω => Y n ω i))
    (hind : ∀ n i j, i ≠ j →
      IndepFun (fun ω => Y n ω i) (fun ω => Y n ω j) μ)
    (hgrow : Tendsto (fun n => Fintype.card (ι n)) atTop atTop)
    (hdom : ∀ c : ℝ, ∀ᶠ n in atTop, ∀ i,
      μ.real {ω | Y n ω i < c} ≤ (B n : Measure ℝ).real (Set.Iio c)) :
    ControlsCounts μ Y B := by
  have hne : ∀ᶠ n in atTop, Nonempty (ι n) := by
    filter_upwards [hgrow.eventually (eventually_gt_atTop 0)] with n hn
    exact Fintype.card_pos_iff.mp hn
  apply controlsCounts_of_sparse μ Y B (fun _ i j => i = j) hmeas hind hne hdom
  have hlim : Tendsto (fun n => 1 / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hgrow
  apply hlim.congr'
  filter_upwards [hne] with n hn
  let _ := hn
  exact (Blocks.overlapFraction_eq (κ := ι n)).symm

end MathEconLib.Statistics.Subsampling
