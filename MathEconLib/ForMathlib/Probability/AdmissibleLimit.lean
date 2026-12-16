/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Probability.SwitchingConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Admissible limits

A sequence of simple processes has a common lower bound throughout the interval,
is Cauchy uniformly in probability, and is Cauchy under elementary predictable
transforms. A claim is covered when the terminal shortfall along such a sequence
tends to zero almost surely. We extract a subsequence converging uniformly in
time almost surely and prove that its terminal value dominates the claim.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma ae_geometric {E : ℕ → Set Ω} (he : ∀ n, P.real (E n) ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  have h (n) : P (E n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    rw [← ofReal_measureReal (μ := P) (s := E n)]
    apply (ENNReal.ofReal_le_ofReal (he n)).trans
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  exact ae_eventually_notMem (lt_of_le_of_lt (tsum_le_tsum h)
    (tsum_geometric_lt_top.mpr (by simp))).ne

private lemma uniform_limit {F : ℕ → I → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ t, ‖F n t - F (n + 1) t‖ < (1 / 2 : ℝ) ^ n) :
    ∃ y, TendstoUniformly F y atTop := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  let X (t : I) (n : ℕ) := F (n + k) t
  have hd (t : I) (n : ℕ) : dist (X t n) (X t (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    unfold X
    rw [dist_eq_norm, show n + 1 + k = n + k + 1 by omega, one_mul]
    apply (hk (n + k) (Nat.le_add_left _ _) t).le.trans
    exact pow_le_pow_of_le_one one_half_pos.le one_half_lt_one.le (Nat.le_add_right n k)
  choose y hy using fun t ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ one_half_lt_one (hd t))
  refine ⟨y, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le
      (one_half_lt_one (α := ℝ))).const_mul 1).div_const (1 - 1 / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (N + k)] with n hn
  intro t
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one (hd t) (hy t) j)
    (hN j (by omega))

variable [ConditionallyCompleteLinearOrderBot I] {𝓕 : Filtration I m}
    {G : Submodule ℝ (I → Ω → ℝ)} {Z : ℕ → I → Ω → ℝ}

omit [ConditionallyCompleteLinearOrderBot I] in
/-- A sequence uniformly Cauchy in probability has a subsequence converging
uniformly in time almost surely. No measurability of a supremum is required. -/
public theorem CauchyUniformInProbability.subsequence (h : CauchyUniformInProbability P Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∃ y, TendstoUniformly (fun n t ↦ Z (φ n) t ω) y atTop := by
  choose N hN using fun n : ℕ ↦ h ((1 / 2) ^ n) (by positivity) ((1 / 2) ^ n) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun n k ↦ max (k + 1) (N (n + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn : ∀ n, N n ≤ φ n
    | 0 => le_rfl
    | n + 1 => le_max_right _ _
  refine ⟨φ, hφ, ?_⟩
  have he := ae_geometric fun n ↦ (hN n (φ n) (hn n) (φ (n + 1))
    ((hn n).trans (hφ.monotone (Nat.le_succ n)))).le
  filter_upwards [he] with ω hω
  apply uniform_limit
  filter_upwards [hω] with n hw
  exact fun t ↦ lt_of_not_ge fun hw' ↦ hw ⟨t, hw'⟩

variable [OrderTop I] {f : Ω → ℝ}

/-- A sequence of elementary processes with a common pathwise lower bound,
Cauchy uniformly in probability and under predictable transforms, whose
terminal shortfall relative to `f` vanishes almost surely. -/
@[expose] public def Covered (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) (f : Ω → ℝ) : Prop :=
  ∃ (Z : ℕ → I → Ω → ℝ) (b : ℝ), (∀ n, Z n ∈ G) ∧
    (∀ n, ∀ᵐ ω ∂P, ∀ t, b ≤ Z n t ω) ∧ CauchyUniformInProbability P Z ∧
    CauchyInTransforms 𝓕 P Z ∧
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f ω - ε ≤ Z n ⊤ ω

/-- Every covered claim has an almost surely uniformly convergent sequence
of elementary hedges whose limit dominates the claim at the last date. -/
public lemma Covered.uniform_limit (h : Covered 𝓕 P G f) :
    ∃ (Y : ℕ → I → Ω → ℝ) (b : ℝ), (∀ n, Y n ∈ G) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ t, b ≤ Y n t ω) ∧ CauchyUniformInProbability P Y ∧
      ∀ᵐ ω ∂P, ∃ y, TendstoUniformly (fun n t ↦ Y n t ω) y atTop ∧ f ω ≤ y ⊤ := by
  obtain ⟨Z, b, hz, hb, hc, _, he⟩ := h
  obtain ⟨φ, hφ, hu⟩ := hc.subsequence
  refine ⟨Z ∘ φ, b, fun _ ↦ hz _, fun _ ↦ hb _, ?_, ?_⟩
  · intro ε hε δ hδ
    obtain ⟨N, hN⟩ := hc ε hε δ hδ
    exact ⟨N, fun i hi j hj ↦ hN _ (hi.trans (hφ.id_le i)) _ (hj.trans (hφ.id_le j))⟩
  · filter_upwards [hu, he] with ω ⟨y, hy⟩ hw
    refine ⟨y, hy, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    exact sub_le_iff_le_add.mp (ge_of_tendsto (hy.tendsto_at ⊤)
      (hφ.tendsto_atTop.eventually (hw ε hε)))

variable [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- A common lower bound and simple approximate coverage in probability
suffice under the small-loss test. -/
public theorem covered_of_candidates (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (G.map (LinearMap.proj ⊤))) {a : ℝ} (ha : 0 < a)
    (hf : ∀ r : ℝ, 0 < r → ∃ X, Switching.Candidate P G a f r X) : Covered 𝓕 P G f := by
  obtain ⟨Y, hy, hc⟩ := Switching.exists_cauchy_candidates hg ht ha hf
  have hm (n) := (hy n).mem
  refine ⟨Y, -a, hm, fun n ↦ (hy n).lower, hc, hg.cauchyInTransforms ht hm hc, ?_⟩
  filter_upwards [ae_geometric fun n ↦ (hy n).shortfall] with ω hw
  intro ε hε
  filter_upwards [hw, (tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le
    (one_half_lt_one (α := ℝ))).eventually (ge_mem_nhds hε)] with n hn h
  exact (sub_le_sub_left h _).trans (le_of_not_gt hn)

end ProbabilityTheory
