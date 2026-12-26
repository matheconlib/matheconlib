/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Factors
public import MathEconLibExamples.Econometrics.SyntheticDiD.DonorPools
public import MathEconLibExamples.Econometrics.SyntheticDiD.Intervals
public import MathEconLibExamples.Econometrics.SyntheticDiD.Optimality
public import MathEconLibExamples.Econometrics.SyntheticDiD.Paper
import Mathlib.Tactic.Linarith

/-!
# Synthetic difference in differences

Use `paperEstimates_eq_regressionEstimates` for the common-adoption estimator of
Arkhangelsky et al. (2021). Use `estimates_and_effects` to separate optimizer
ambiguity from restrictions on untreated outcomes. The time-weight diagnostic
also applies to weights outside the optimizer set. See `docs/SyntheticDiD.md`.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ν : FinDist I) (π : FinDist A) (Y : Panel C I B A)

/-- With fixed donors, a bound survives arbitrary time weighting exactly when
it survives putting all weight on each pre-treatment date in turn. -/
theorem all_time_weights_iff (ω : FinDist C) (lo hi : ℝ) :
    (∀ l : FinDist B, contrast ω ν l π Y ∈ Set.Icc lo hi) ↔
      ∀ b : B, timePayoff ω ν π Y b ∈ Set.Icc lo hi := by
  classical
  constructor
  · intro h b
    simpa only [contrast_eq_time, FinDist.expect_pure] using h (FinDist.pure b)
  · intro h l
    rw [contrast_eq_time]
    exact ⟨(l.expect_const lo).symm.le.trans (l.expect_mono _ _ fun b ↦ (h b).1),
      (l.expect_mono _ _ fun b ↦ (h b).2).trans (l.expect_const hi).le⟩

/-- A drift bound valid for some optimal fit expands the interval of estimates
by the tolerance on both sides. Each point has an admissible causal witness. -/
theorem effects_someFit_eq {r s lo hi δ : ℝ} (hle : lo ≤ hi) (hδ : 0 ≤ δ)
    (hset : estimates ν π Y r s = Set.Icc lo hi) :
    effects ν π Y r s (someFit δ) = Set.Icc (lo - δ) (hi + δ) := by
  ext θ
  rw [mem_someFit_iff, hset, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, hd⟩
    obtain ⟨h₁, h₂⟩ := abs_le.mp hd
    constructor <;> linarith [hx.1, hx.2]
  · rintro ⟨hl, hu⟩
    refine ⟨max lo (θ - δ), ⟨le_max_left _ _, max_le hle (by linarith)⟩,
      abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [le_max_right lo (θ - δ)]
    · have hm : max lo (θ - δ) ≤ θ + δ := max_le (by linarith) (by linarith)
      linarith

/-- For arbitrary nonnegative penalties, the same two attainable endpoints
determine both sharp causal sensitivity sets. The second set can be empty. -/
theorem estimates_and_effects [Nonempty C] [Nonempty B] {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ estimates ν π Y r s = Set.Icc lo hi ∧
      ∀ δ : ℝ, 0 ≤ δ →
        effects ν π Y r s (someFit δ) = Set.Icc (lo - δ) (hi + δ) ∧
        effects ν π Y r s (everyFit δ) = Set.Icc (hi - δ) (lo + δ) := by
  obtain ⟨lo, hi, hle, hset⟩ := estimates_eq_Icc ν π Y hr hs
  refine ⟨lo, hi, hle, hset, fun δ hδ ↦
    ⟨effects_someFit_eq ν π Y hle hδ hset, effects_everyFit_eq ν π Y r s δ lo hi ?_ ?_⟩⟩
  · rw [hset]
    exact ⟨⟨le_rfl, hle⟩, fun _ hx ↦ hx.1⟩
  · rw [hset]
    exact ⟨⟨hle, le_rfl⟩, fun _ hx ↦ hx.2⟩

omit [Fintype C] in
/-- For finitely many nonempty donor pools the common drift threshold is
attained. The union of the individual estimate intervals may have gaps. -/
theorem finite_donor_pool_bounds {K : Type*} [Finite K] [Nonempty K] [Nonempty B]
    {D : K → Type*} [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)]
    (e : ∀ k, D k → C) (r s : K → ℝ) (hr : ∀ k, 0 ≤ r k) (hs : ∀ k, 0 ≤ s k) :
    ∃ lo hi : ℝ, IsLeast (pooledEstimates e ν π Y r s) lo ∧
      IsGreatest (pooledEstimates e ν π Y r s) hi ∧
      ∀ δ : ℝ, (donorPoolEffects e ν π Y r s (fun _ ↦ δ)).Nonempty ↔
        (hi - lo) / 2 ≤ δ := by
  classical
  let := Fintype.ofFinite K
  choose a b hab hset using fun k ↦
    estimates_eq_Icc ν π (restrictDonors (e k) Y) (hr k) (hs k)
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image b Finset.univ_nonempty
  have lower : IsLeast (pooledEstimates e ν π Y r s) (a i) := by
    refine ⟨⟨i, ?_⟩, ?_⟩
    · rw [hset i]
      exact ⟨le_rfl, hab i⟩
    · rintro x ⟨k, hx⟩
      rw [hset k] at hx
      exact (hmin k (Finset.mem_univ _)).trans hx.1
  have upper : IsGreatest (pooledEstimates e ν π Y r s) (b j) := by
    refine ⟨⟨j, ?_⟩, ?_⟩
    · rw [hset j]
      exact ⟨hab j, le_rfl⟩
    · rintro x ⟨k, hx⟩
      rw [hset k] at hx
      exact hx.2.trans (hmax k (Finset.mem_univ _))
  exact ⟨_, _, lower, upper, fun δ ↦
    donorPools_compatible_iff e ν π Y r s δ _ _ lower upper⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
