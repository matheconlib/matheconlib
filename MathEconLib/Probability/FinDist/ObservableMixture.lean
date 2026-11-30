/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Convex
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Observable vectors of finite mixtures

A vector is a mixture of a finite dictionary exactly when it satisfies every
linear support inequality. One common finite distribution represents all
coordinates. The dictionary and coordinate types may be empty; the maximum
formulation requires a nonempty dictionary.

## Main statements

* `isMixture_iff_mem_convexHull`: mixture membership is convex-hull membership.
* `isMixture_iff_forall_exists_dot_ge`: exact support inequalities, allowing empty types.
* `isMixture_iff_noSureGain`: finite de Finetti coherence as absence of a sure gain.
* `isMixture_iff_forall_dot_le_supportValue`: maximum-support formulation.

## References and provenance

R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton University Press.
[Publisher](https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf).
The support characterization is the finite convex-hull consequence of separation;
this module does not formalize the full theory of polyhedral representations.

Bruno de Finetti (1937), *La prévision : ses lois logiques, ses sources subjectives*,
Annales de l'institut Henri Poincaré **7**(1), 1–68, especially pp. 6–8.
[Numdam](https://www.numdam.org/item/AIHP_1937__7_1_1_0/).

Stephen A. Clark (1996), *The random utility model with an infinite choice space*,
Economic Theory **7**(1), 179–189.
[DOI: 10.1007/BF01212189](https://doi.org/10.1007/BF01212189).
The no-sure-gain corollary gives the finite coherence interpretation. It does not
formalize Clark's infinite-choice-space theorem or de Finetti's exchangeability theorem.

Ported from Victor H. Aguiar's finite random-utility development,
module `FiniteMixtureHV`.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.Probability.FiniteMixture

variable {T J : Type*} [Fintype T] [Fintype J]

/-- A single probability distribution represents every coordinate. -/
def IsMixture (v : T → J → ℝ) (p : J → ℝ) : Prop :=
  ∃ d : FinDist T, ∀ j, p j = ∑ t, d.pmf t * v t j

omit [Fintype J] in
/-- Coordinate mixture equations specify one vector expectation. -/
lemma isMixture_iff_exists_expect_eq (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∃ μ : FinDist T, μ.expect v = p := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, funext fun j => by simpa [FinDist.expect, Finset.sum_apply] using (hμ j).symm⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, fun j => by simp [FinDist.expect, Finset.sum_apply]⟩

omit [Fintype J] in
/-- Finite probability weights give exactly the convex hull of the dictionary. -/
lemma isMixture_iff_mem_convexHull (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ p ∈ convexHull ℝ (Set.range v) :=
  (isMixture_iff_exists_expect_eq v p).trans (FinDist.exists_expect_eq_iff_mem_convexHull v p)

/-- A continuous linear functional is represented by its coordinate weights. -/
lemma dual_eq_dot [DecidableEq J] (f : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) :
    f x = dotProduct (fun j => f (Pi.single j 1)) x := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  have hj : Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : j = k <;> simp [h]
  rw [hj, map_smul]
  simp [mul_comm]

/-- Exact finite H/V equivalence, with an attained support bound. -/
theorem isMixture_iff_forall_exists_dot_ge
    (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∀ w : J → ℝ, ∃ t : T, dotProduct w p ≤ dotProduct w (v t) := by
  classical
  constructor
  · intro h w
    obtain ⟨μ, rfl⟩ := (isMixture_iff_exists_expect_eq v p).mp h
    obtain ⟨a, _⟩ := μ.exists_pmf_pos
    let _ : Nonempty T := ⟨a⟩
    obtain ⟨t, ht⟩ := Finite.exists_max (fun t => dotProduct w (v t))
    refine ⟨t, ?_⟩
    calc
      dotProduct w (μ.expect v) = μ.expect (fun s => dotProduct w (v s)) := by
        simp only [FinDist.expect, dotProduct_sum, dotProduct_smul]
      _ ≤ μ.expect (fun _ => dotProduct w (v t)) := FinDist.expect_mono μ _ _ ht
      _ = _ := FinDist.expect_const μ _
  · intro h
    rw [isMixture_iff_mem_convexHull]
    by_contra hp
    obtain ⟨f, a, hfa, hap⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range v))
      ((Set.finite_range v).isClosed_convexHull ℝ) hp
    obtain ⟨t, ht⟩ := h (fun j => f (Pi.single j 1))
    rw [← dual_eq_dot, ← dual_eq_dot] at ht
    exact (not_le_of_gt ((hfa (v t) (subset_convexHull ℝ _ (Set.mem_range_self t))).trans hap)) ht

/-- Finite de Finetti coherence: mixture membership is equivalent to the absence
of stakes whose gain at the quoted vector is strictly positive in every dictionary
state. This is the finite betting interpretation used in Clark (1996); it also
allows an empty dictionary or coordinate type. -/
theorem isMixture_iff_noSureGain (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ¬ ∃ s : J → ℝ, ∀ t, 0 < dotProduct s p - dotProduct s (v t) := by
  classical
  rw [isMixture_iff_forall_exists_dot_ge]
  simp only [not_exists, not_forall, sub_pos, not_lt]

/-- The maximum score over the nonempty finite dictionary. -/
noncomputable def supportValue [Nonempty T] (v : T → J → ℝ) (w : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t => dotProduct w (v t))

/-- The attained-bound and maximum formulations are equivalent. -/
lemma le_supportValue_iff [Nonempty T] (v : T → J → ℝ) (p w : J → ℝ) :
    dotProduct w p ≤ supportValue v w ↔ ∃ t, dotProduct w p ≤ dotProduct w (v t) := by
  classical
  simp [supportValue, Finset.le_sup'_iff]

/-- Exact finite H/V equivalence in maximum-support form. -/
theorem isMixture_iff_forall_dot_le_supportValue [Nonempty T]
    (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∀ w, dotProduct w p ≤ supportValue v w := by
  simp_rw [le_supportValue_iff]
  exact isMixture_iff_forall_exists_dot_ge v p

end MathEconLib.Probability.FiniteMixture
