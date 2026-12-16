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
# Centered separation and separating lotteries

A finite target law `p` is not a mixture of competing laws `β t` exactly when some charge
`ℓ : J → ℝ` has zero expectation under `p` and strictly positive expectation under every `β t`
(`FiniteMixture.not_isMixture_iff_exists_centered`). This is the betting form of separation: a
stake vector `σ` with a sure gain against the competing laws turns into the centered charge
`ℓ u = σ ⬝ᵥ p - σ u`, whose expectation under `β t` is the gain `σ ⬝ᵥ p - σ ⬝ᵥ β t`. Conversely,
a mixture of the competing laws would give the charge a strictly positive expectation under `p`.
The competing family may be empty, in which case `ℓ = 0` is a witness. Negating the charge, the
target earns expected reward zero and every competing law strictly less. Taking such a charge for
every member of a convexly independent family gives a strictly proper score on the family with
common truthful expected reward zero; one charge alone covers only its target.

Taking the target to be `β s` and the competing laws to be the `β t` with `t ≠ s` gives the
separating lottery of Crémer and McLean's full surplus extraction theorem
(`MathEconLib.Mechanism.DirectMechanism.Quasilinear.exists_fullSurplusExtraction`).

## Main statements

* `FiniteMixture.not_isMixture_iff_exists_centered`: centered separation for finite laws.
* `FiniteMixture.not_isMixture_iff_notMem_convexHull`: the mixture form of convex independence at
  `s` is the convex-hull form used by Crémer and McLean.
* `FiniteMixture.forall_not_isMixture_iff_convexIndependent`: convex independence at every index
  is Mathlib's `ConvexIndependent`.
* `FinDist.exists_separating_lottery`: the separating lottery for one law against the others.

## References

Jacques Crémer and Richard P. McLean (1988), *Full Extraction of the Surplus in Bayesian and
Dominant Strategy Auctions*, *Econometrica* **56**(6), 1247–1257,
[JSTOR 1913096](https://www.jstor.org/stable/1913096). The lottery is the side bet in the proof
of their Theorem 2.

## Implementation notes

Adapted from the standalone formalization by Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz (Palomar entry PALOMAR-2026-10-02-000003 v1, source
https://github.com/Arthur742Ramos/cremer-mclean-lean at commit `e0578ad`), where the lottery was
obtained from `geometric_hahn_banach_point_closed`. Here it is a corollary of the library's finite
no-sure-gain theorem `FiniteMixture.isMixture_iff_noSureGain`. Because each law is a probability
distribution, no full-support or normalization hypothesis is needed. The source is
Copyright (c) 2026 Arthur Freitas Ramos and is distributed under the BSD 3-Clause License, whose
notice is reproduced in `licenses/cremer-mclean-lean.txt`.

## Tags

convex independence, centered separation, separating hyperplane, side bets, lotteries
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Probability

/-- The expectation of `c - σ` under a distribution is `c` minus the expected stake. -/
lemma FinDist.expect_const_sub_eq_sub_dotProduct {J : Type*} [Fintype J] (b : FinDist J) (c : ℝ)
    (σ : J → ℝ) :
    b.expect (fun u ↦ c - σ u) = c - σ ⬝ᵥ b.pmf := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, b.sum_one, one_mul, dotProduct]
  exact congrArg (c - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

namespace FiniteMixture

variable {T J : Type*} [Fintype T] [Fintype J]

/-- Centered separation for finite laws. A target law `p` is not a mixture of the competing laws
`β t` exactly when some charge `ℓ` has zero expectation under `p` and strictly positive expectation
under every `β t`. The competing family may be empty. -/
theorem not_isMixture_iff_exists_centered (β : T → FinDist J) (p : FinDist J) :
    ¬ IsMixture (fun t ↦ (β t).pmf) p.pmf ↔
      ∃ ℓ : J → ℝ, p.expect ℓ = 0 ∧ ∀ t, 0 < (β t).expect ℓ := by
  constructor
  · intro h
    rw [isMixture_iff_noSureGain, not_not] at h
    obtain ⟨σ, hσ⟩ := h
    refine ⟨fun u ↦ σ ⬝ᵥ p.pmf - σ u, ?_, fun t ↦ ?_⟩
    · rw [FinDist.expect_const_sub_eq_sub_dotProduct, sub_self]
    · rw [FinDist.expect_const_sub_eq_sub_dotProduct]
      exact hσ t
  · rintro ⟨ℓ, hp, hβ⟩ ⟨μ, hμ⟩
    obtain ⟨t, ht⟩ := μ.exists_pmf_pos
    have hsum : p.expect ℓ = ∑ t, μ.pmf t * (β t).expect ℓ := by
      simp only [FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hμ u, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hpos : 0 < ∑ t, μ.pmf t * (β t).expect ℓ :=
      lt_of_lt_of_le (mul_pos ht (hβ t))
        (Finset.single_le_sum (f := fun t ↦ μ.pmf t * (β t).expect ℓ)
          (fun t _ ↦ mul_nonneg (μ.nonneg t) (hβ t).le) (Finset.mem_univ t))
    linarith

variable [DecidableEq T]

omit [Fintype J] in
/-- The mixture form of convex independence at `s` is the convex-hull form: `v s` is not in the
convex hull of the other vectors. -/
theorem not_isMixture_iff_notMem_convexHull (v : T → J → ℝ) (s : T) :
    ¬ IsMixture (fun t : {t // t ≠ s} ↦ v t) (v s) ↔ v s ∉ convexHull ℝ (v '' {t | t ≠ s}) := by
  rw [isMixture_iff_mem_convexHull]
  have hrange : Set.range (fun t : {t // t ≠ s} ↦ v t) = v '' {t | t ≠ s} := by
    ext p
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
  rw [hrange]

omit [Fintype J] in
/-- A family of vectors is convexly independent at every index exactly when it is convexly
independent in Mathlib's sense. -/
theorem forall_not_isMixture_iff_convexIndependent (v : T → J → ℝ) :
    (∀ s, ¬ IsMixture (fun t : {t // t ≠ s} ↦ v t) (v s)) ↔ ConvexIndependent ℝ v := by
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

end FiniteMixture

namespace FinDist

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J]

/-- If `β s` is not a mixture of the other distributions, a lottery has zero expectation under
`β s` and positive expectation under every other `β t`. This is centered separation with target
`β s` against the family `β t`, `t ≠ s`. -/
theorem exists_separating_lottery (β : T → FinDist J) (s : T)
    (h : ¬ FiniteMixture.IsMixture (fun t : {t // t ≠ s} ↦ (β t).pmf) (β s).pmf) :
    ∃ ℓ : J → ℝ, (β s).expect ℓ = 0 ∧ ∀ t ≠ s, 0 < (β t).expect ℓ := by
  obtain ⟨ℓ, hs, ht⟩ :=
    (FiniteMixture.not_isMixture_iff_exists_centered (fun t : {t // t ≠ s} ↦ β t) (β s)).mp h
  exact ⟨ℓ, hs, fun t hts ↦ ht ⟨t, hts⟩⟩

end FinDist

end MathEconLib.Probability
