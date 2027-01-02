/-
Copyright (c) 2026 Siyang Liu, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Convexity and expectations for finite distributions

The mean of a lottery whose positive-probability outcomes lie in a convex set stays in that set,
and finite Jensen's inequality holds for concave functions on that set. Zero-probability outcomes
are unconstrained.

## Main statements

* `FinDist.expect_mem_of_convex`: The mean stays in a convex set containing the support.
* `FinDist.exists_expect_eq_iff_mem_convexHull`: Attainable expectations form the convex hull.
* `FinDist.exists_expect_range_eq_Icc`: Scalar expectations on a nonempty compact family closed
  under mixtures fill a closed interval.
* `FinDist.map_expect`: Affine observations commute with expectation under a fixed lottery.
* `FinDist.exists_expect_comp_eq_iff`: An observed mean lifts to a full mean.
* `FinDist.expect_comp_le_of_concaveOn`: Finite Jensen's inequality for concave functions.

## Tags

probability, finite distributions, expectation, convexity, Jensen
-/

@[expose] public section

namespace MathEconLib.Probability

namespace FinDist

variable {α E β : Type*} [Fintype α] [AddCommGroup E] [Module ℝ E]

/-- If the positive-probability outcomes lie in a convex set, so does the expectation. -/
lemma expect_mem_of_convex {s : Set E} (hs : Convex ℝ s) (d : FinDist α) {x : α → E}
    (hx : ∀ a, 0 < d.pmf a → x a ∈ s) : d.expect x ∈ s := by
  rw [expect_eq_sum_support]
  exact hs.sum_mem (fun a _ ↦ d.nonneg a) d.sum_support_pmf
    fun a ha ↦ hx a (Finset.mem_filter.mp ha).2

/-- The attainable expectations of a finite lottery form the convex hull of its outcomes. -/
lemma exists_expect_eq_iff_mem_convexHull (v : α → E) (p : E) :
    (∃ μ : FinDist α, μ.expect v = p) ↔ p ∈ convexHull ℝ (Set.range v) := by
  classical
  constructor
  · rintro ⟨μ, rfl⟩
    exact expect_mem_of_convex (convex_convexHull _ _) μ fun a _ =>
      subset_convexHull _ _ (Set.mem_range_self a)
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, hw, hsum, rfl⟩
    refine ⟨⟨fun a => if a ∈ s then w a else 0, ?_, ?_⟩, ?_⟩
    · intro a
      dsimp only
      split_ifs with ha
      · exact hw a ha
      · exact le_rfl
    · simpa using hsum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      change ∑ a, (if a ∈ s then w a else 0) • v a = _
      simp [ite_smul]

/-- For a fixed payoff, expectation is continuous in the probability weights. -/
lemma continuous_expect {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] (f : α → F) :
    Continuous (fun d : FinDist α ↦ d.expect f) := by
  simp only [expect_eq_sum, pmf]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- The range of a scalar expectation over a nonempty compact family of laws closed under
mixtures is an interval with attained endpoints. The endpoints may coincide.

Adapted from Victor H. Aguiar's moment-constrained range argument in
[synthetic DiD](https://github.com/matheconlib/matheconlib/pull/1371). -/
lemma exists_expect_range_eq_Icc {K : Set (FinDist α)} (hn : K.Nonempty) (hk : IsCompact K)
    (hm : ∀ u ∈ K, ∀ v ∈ K, ∀ t : unitInterval, mixture t u v ∈ K) (z : α → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ (fun d : FinDist α ↦ d.expect z) '' K = Set.Icc lo hi := by
  obtain ⟨u, hu, hlo⟩ := hk.exists_isMinOn hn (continuous_expect z).continuousOn
  obtain ⟨v, hv, hhi⟩ := hk.exists_isMaxOn hn (continuous_expect z).continuousOn
  have hcv : Convex ℝ ((fun d : FinDist α ↦ d.expect z) '' K) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ p q hp hq hpq
    obtain rfl : q = 1 - p := by linarith
    let t : unitInterval := ⟨p, hp, by linarith⟩
    exact ⟨mixture t a b, hm a ha b hb t, expect_mixture t a b z⟩
  refine ⟨u.expect z, v.expect z, hlo hv, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hlo ha, hhi ha⟩
  · exact hcv.ordConnected.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

/-- An affine map carries the expectation of a lottery to the expectation of its image. -/
lemma map_expect [AddCommGroup β] [Module ℝ β] (f : E →ᵃ[ℝ] β) (μ : FinDist α) (v : α → E) :
    f (μ.expect v) = μ.expect (f ∘ v) := by
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ μ.sum_one, expect] using
    Finset.univ.map_affineCombination v μ.pmf μ.sum_one f

/-- An observed expectation has a full-vector lift under the same finite lottery. -/
lemma exists_expect_comp_eq_iff [AddCommGroup β] [Module ℝ β] (f : E →ᵃ[ℝ] β)
    (v : α → E) (y : β) :
    (∃ μ : FinDist α, μ.expect (f ∘ v) = y) ↔
      ∃ x : E, (∃ μ : FinDist α, μ.expect v = x) ∧ f x = y := by
  constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨μ.expect v, ⟨μ, rfl⟩, map_expect f μ v⟩
  · rintro ⟨_, ⟨μ, rfl⟩, rfl⟩
    exact ⟨μ, (map_expect f μ v).symm⟩

/-- **Jensen's inequality** for a concave function and a finite distribution. Only the
positive-probability outcomes need to lie in the domain. -/
lemma expect_comp_le_of_concaveOn [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module ℝ β] [IsStrictOrderedModule ℝ β] {s : Set E} {f : E → β} (hf : ConcaveOn ℝ s f)
    (d : FinDist α) {x : α → E} (hx : ∀ a, 0 < d.pmf a → x a ∈ s) :
    d.expect (f ∘ x) ≤ f (d.expect x) := by
  rw [expect_eq_sum_support, expect_eq_sum_support]
  exact hf.le_map_sum (fun a _ ↦ d.nonneg a) d.sum_support_pmf
    fun a ha ↦ hx a (Finset.mem_filter.mp ha).2

end FinDist

end MathEconLib.Probability
