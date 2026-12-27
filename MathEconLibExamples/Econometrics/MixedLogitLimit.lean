/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.MixedLogitInterpolation
public import Mathlib.Topology.Order.Compact
import MathEconLibExamples.Econometrics.CriterionError
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Global convergence of approximate profiled GMM minimizers

Uniform criterion approximation and vanishing global optimization error imply
convergence to the unique minimizer of a continuous criterion on a compact feasible
set. No differentiability of the approximate criteria is required. Analytic profile
expansions of any order may supply the uniform approximation premise; establishing
that premise for the actual model is separate from this optimization theorem.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitLimit

open Filter Set
open scoped Topology BigOperators

variable {Θ : Type*} [MetricSpace Θ]

/-- Compactness gives a positive criterion gap outside each positive-radius ball
around the unique minimizer. The conclusion also covers an empty exterior. -/
theorem compact_separation {K : Set Θ} (hK : IsCompact K) {Q : Θ → ℝ}
    (hQ : ContinuousOn Q K) {xstar : Θ}
    (hmin : ∀ x ∈ K, Q xstar ≤ Q x)
    (hunique : ∀ x ∈ K, Q x = Q xstar → x = xstar)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, r ≤ dist x xstar → Q xstar + δ ≤ Q x := by
  let S := K \ Metric.ball xstar r
  have hS : IsCompact S := hK.diff Metric.isOpen_ball
  by_cases hs : S.Nonempty
  · obtain ⟨y, hy, hmy⟩ := hS.exists_isMinOn hs (hQ.mono Set.sdiff_subset)
    have hne : y ≠ xstar := by
      intro he
      have hn := hy.2
      apply hn
      simp [he, Metric.mem_ball, hr]
    have hstrict : Q xstar < Q y := lt_of_le_of_ne (hmin y hy.1) (by
      intro he
      exact hne (hunique y hy.1 he.symm))
    refine ⟨Q y - Q xstar, sub_pos.mpr hstrict, ?_⟩
    intro x hx hdist
    have hm : Q y ≤ Q x := hmy ⟨hx, by simpa [Metric.mem_ball] using not_lt.mpr hdist⟩
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx hdist
    exact False.elim (hs ⟨x, hx, by simpa [Metric.mem_ball] using not_lt.mpr hdist⟩)

omit [MetricSpace Θ] in
/-- A uniform criterion error and a global optimization tolerance bound the exact
criterion excess by twice the approximation error plus the tolerance. -/
theorem criterion_excess_bound {K : Set Θ} {Q A : Θ → ℝ} {x xstar : Θ}
    (hx : x ∈ K) (hstar : xstar ∈ K) {ε τ : ℝ}
    (happrox : ∀ y ∈ K, |A y - Q y| ≤ ε)
    (hopt : ∀ y ∈ K, A x ≤ A y + τ) :
    Q x ≤ Q xstar + 2 * ε + τ := by
  simpa only [two_mul] using criterion_excess_le_of_two_point_error (Q := Q) (A := A)
    (abs_le.mp (happrox x hx)).1 (abs_le.mp (happrox xstar hstar)).2 (hopt xstar hstar)

/-- Quantitative localization: a criterion error smaller than a separation gap
forces an approximate global optimizer inside the corresponding ball. -/
theorem localization_of_gap {K : Set Θ} {Q A : Θ → ℝ} {x xstar : Θ}
    (hx : x ∈ K) (hstar : xstar ∈ K) {ε τ δ r : ℝ}
    (happrox : ∀ y ∈ K, |A y - Q y| ≤ ε)
    (hopt : ∀ y ∈ K, A x ≤ A y + τ)
    (hgap : ∀ y ∈ K, r ≤ dist y xstar → Q xstar + δ ≤ Q y)
    (herror : 2 * ε + τ < δ) : dist x xstar < r := by
  by_contra h
  have hsep := hgap x hx (le_of_not_gt h)
  have hex := criterion_excess_bound hx hstar happrox hopt
  linarith

/-- Global convergence for any sequence of uniformly accurate criteria and
vanishing global optimization tolerances. This includes approximation orders
beyond four, provided their errors converge uniformly on the feasible set. -/
theorem approximate_minimizers_tendsto {K : Set Θ} (hK : IsCompact K)
    {Q : Θ → ℝ} (hQ : ContinuousOn Q K) {xstar : Θ} (hstar : xstar ∈ K)
    (hmin : ∀ x ∈ K, Q xstar ≤ Q x)
    (hunique : ∀ x ∈ K, Q x = Q xstar → x = xstar)
    (Qn : ℕ → Θ → ℝ) (xn : ℕ → Θ) (ε τ : ℕ → ℝ)
    (hxn : ∀ n, xn n ∈ K)
    (happrox : ∀ n y, y ∈ K → |Qn n y - Q y| ≤ ε n)
    (hopt : ∀ n y, y ∈ K → Qn n (xn n) ≤ Qn n y + τ n)
    (hε : Tendsto ε atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto xn atTop (𝓝 xstar) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨δ, hδ, hgap⟩ := compact_separation hK hQ hmin hunique hr
  have he : Tendsto (fun n => 2 * ε n + τ n) atTop (𝓝 (0:ℝ)) := by
    simpa using (hε.const_mul 2).add hτ
  have hev : ∀ᶠ n in atTop, 2 * ε n + τ n < δ := he.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn
  exact localization_of_gap (hxn n) hstar (happrox n) (hopt n) hgap hn


/-- Quadratic interpolation of finitely many continuous residuals gives convergent
sum-of-squares minimizers when all three node errors vanish uniformly. Compactness
supplies a common residual bound; the interpolation error is at most `5/4` times
the node error. No continuity of the sampled values or interpolation coordinates
is assumed. Global optimization tolerances must also vanish. -/
theorem interpolated_leastSquares_minimizers_tendsto {ι : Type*} [Fintype ι]
    {K : Set Θ} (hK : IsCompact K) (g : Θ → ι → ℝ)
    (hg : ∀ i, ContinuousOn (fun x => g x i) K)
    (a b c : ℕ → Θ → ι → ℝ) (u : ℕ → Θ → ℝ) (e τ : ℕ → ℝ)
    (hu : ∀ n x, x ∈ K → 0 ≤ u n x ∧ u n x ≤ 1)
    (hnodes : ∀ n x, x ∈ K → ∀ i,
      |a n x i - g x i| ≤ e n ∧ |b n x i - g x i| ≤ e n ∧
        |c n x i - g x i| ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 0))
    (xn : ℕ → Θ) (hxn : ∀ n, xn n ∈ K) {xstar : Θ} (hstar : xstar ∈ K)
    (hmin : ∀ x ∈ K, (∑ i, g xstar i ^ 2) ≤ ∑ i, g x i ^ 2)
    (hunique : ∀ x ∈ K, (∑ i, g x i ^ 2) = (∑ i, g xstar i ^ 2) → x = xstar)
    (hopt : ∀ n x, x ∈ K →
      (∑ i, MixedLogitInterpolation.interpolate (a n (xn n) i) (b n (xn n) i)
        (c n (xn n) i) (u n (xn n)) ^ 2) ≤
      (∑ i, MixedLogitInterpolation.interpolate (a n x i) (b n x i)
        (c n x i) (u n x) ^ 2) + τ n) :
    Tendsto xn atTop (𝓝 xstar) := by
  classical
  let q := fun n x i => MixedLogitInterpolation.interpolate (a n x i) (b n x i)
    (c n x i) (u n x)
  let d := fun n => (5 / 4 : ℝ) * e n
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (continuousOn_finsetSum Finset.univ (fun i _ => (hg i).abs))
  have hb : ∀ x ∈ K, ∀ i, |g x i| ≤ B := by
    intro x hx i
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (g x j))
      (Finset.mem_univ i)).trans (hB ⟨x, hx, rfl⟩)
  have hq : ∀ n x, x ∈ K → ∀ i, |q n x i - g x i| ≤ d n := by
    intro n x hx i
    exact MixedLogitInterpolation.interpolation_error _ _ _ _ _ _
      (hu n x hx).1 (hu n x hx).2 (hnodes n x hx i).1
      (hnodes n x hx i).2.1 (hnodes n x hx i).2.2
  have herror : ∀ n x, x ∈ K →
      |(∑ i, q n x i ^ 2) - ∑ i, g x i ^ 2| ≤
        (Fintype.card ι : ℝ) * (d n * (d n + 2 * B)) := by
    intro n x hx
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |q n x i ^ 2 - g x i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, d n * (d n + 2 * B) := by
        apply Finset.sum_le_sum
        intro i _
        have hs : |q n x i + g x i| ≤ d n + 2 * B := by
          calc
            _ = |(q n x i - g x i) + (g x i + g x i)| := by congr 1; ring
            _ ≤ |q n x i - g x i| + (|g x i| + |g x i|) :=
              (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
            _ ≤ _ := by linarith [hq n x hx i, hb x hx i]
        have hid : q n x i ^ 2 - g x i ^ 2 =
            (q n x i - g x i) * (q n x i + g x i) := by ring
        rw [hid, abs_mul]
        exact mul_le_mul (hq n x hx i) hs (abs_nonneg _)
          ((abs_nonneg _).trans (hq n x hx i))
      _ = _ := by simp
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using he.const_mul (5 / 4 : ℝ)
  apply approximate_minimizers_tendsto hK
    (continuousOn_finsetSum Finset.univ (fun i _ => (hg i).pow 2))
    hstar hmin hunique (fun n x => ∑ i, q n x i ^ 2) xn
    (fun n => (Fintype.card ι : ℝ) * (d n * (d n + 2 * B))) τ hxn herror hopt
    _ hτ
  simpa using (hd.mul (hd.add_const (2 * B))).const_mul (Fintype.card ι : ℝ)

end MathEconLib.Examples.Econometrics.MixedLogitLimit
