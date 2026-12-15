/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Probability.FinDist.ObservableMixture
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Independent

/-!
# Separating lotteries for convexly independent distributions

A finite family of distributions `β : T → FinDist J` is convexly independent at `s` when `β s` is
not a mixture of the distributions `β t` with `t ≠ s`. In that case there is a lottery
`ℓ : J → ℝ` whose expectation is zero under `β s` and strictly positive under every other `β t`.
This is the betting form of separation: a stake vector `σ` with a sure gain against the other
distributions turns into the lottery `ℓ u = σ ⬝ᵥ β s - σ u`, whose expectation under `β t` is the
gain `σ ⬝ᵥ β s - σ ⬝ᵥ β t`.

The lottery is the key step in Crémer and McLean's full surplus extraction theorem
(`MathEconLib.Mechanism.DirectMechanism.Quasilinear.exists_fullSurplusExtraction`). It follows from
`FiniteMixture.isMixture_iff_noSureGain`, so no new separation argument is needed.

## Main statements

* `FinDist.not_isMixture_iff_notMem_convexHull`: the mixture form of convex independence at `s` is
  the convex-hull form used by Crémer and McLean.
* `FinDist.forall_not_isMixture_iff_convexIndependent`: convex independence at every index is
  Mathlib's `ConvexIndependent` for the family of probability vectors.
* `FinDist.exists_separating_lottery`: the separating lottery.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096). The lottery is the side bet in the proof
of their Theorem 2.

## Implementation notes

Ported from the standalone formalization by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz (Palomar entry PALOMAR-2026-10-02-000003 v1, source
https://github.com/Arthur742Ramos/cremer-mclean-lean at commit `e0578ad`, BSD-3-Clause), where the
lottery was obtained from `geometric_hahn_banach_point_closed`. Here it is a corollary of the
library's finite no-sure-gain theorem. Because each `β t` is a probability distribution, no
full-support or normalization hypothesis is needed.

## Tags

convex independence, separating hyperplane, side bets, lotteries
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Probability.FinDist

open FiniteMixture

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J]

/-- The mixture form of convex independence at `s` is the convex-hull form: `β s` is not in the
convex hull of the other distributions. -/
theorem not_isMixture_iff_notMem_convexHull (β : T → FinDist J) (s : T) :
    ¬ IsMixture (fun t : {t // t ≠ s} ↦ (β t).pmf) (β s).pmf ↔
      (β s).pmf ∉ convexHull ℝ ((fun t ↦ (β t).pmf) '' {t | t ≠ s}) := by
  rw [isMixture_iff_mem_convexHull]
  have hrange : Set.range (fun t : {t // t ≠ s} ↦ (β t).pmf) =
      (fun t ↦ (β t).pmf) '' {t | t ≠ s} := by
    ext p
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
  rw [hrange]

/-- A family of distributions is convexly independent at every index exactly when the family of
probability vectors is convexly independent in Mathlib's sense. -/
theorem forall_not_isMixture_iff_convexIndependent (β : T → FinDist J) :
    (∀ s, ¬ IsMixture (fun t : {t // t ≠ s} ↦ (β t).pmf) (β s).pmf) ↔
      ConvexIndependent ℝ (fun t ↦ (β t).pmf) := by
  simp_rw [not_isMixture_iff_notMem_convexHull, convexIndependent_iff_notMem_convexHull_sdiff]
  constructor
  · intro h s A hmem
    refine h s (convexHull_mono ?_ hmem)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht.2, rfl⟩
  · intro h s
    convert h s Set.univ using 4
    ext t
    simp

/-- The expectation of `c - σ` under a distribution is `c` minus the expected stake. -/
lemma expect_const_sub (b : FinDist J) (c : ℝ) (σ : J → ℝ) :
    b.expect (fun u ↦ c - σ u) = c - σ ⬝ᵥ b.pmf := by
  simp only [expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    b.sum_one, one_mul, dotProduct]
  exact congrArg (c - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- If `β s` is not a mixture of the other distributions, a lottery has zero expectation under
`β s` and positive expectation under every other `β t`. -/
theorem exists_separating_lottery (β : T → FinDist J) (s : T)
    (h : ¬ IsMixture (fun t : {t // t ≠ s} ↦ (β t).pmf) (β s).pmf) :
    ∃ ℓ : J → ℝ, (β s).expect ℓ = 0 ∧ ∀ t ≠ s, 0 < (β t).expect ℓ := by
  rw [isMixture_iff_noSureGain, not_not] at h
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun u ↦ σ ⬝ᵥ (β s).pmf - σ u, ?_, fun t ht ↦ ?_⟩
  · rw [expect_const_sub, sub_self]
  · rw [expect_const_sub]
    exact hσ ⟨t, ht⟩

end MathEconLib.Probability.FinDist
