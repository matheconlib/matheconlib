/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Observable vectors of finite mixtures

A vector is a mixture of a finite dictionary exactly when it satisfies every
linear support inequality. One common finite distribution represents all
coordinates. The dictionary and coordinate types may be empty; the maximum
formulation requires a nonempty dictionary.

## Main statements

* `isMixture_iff_mem_convexHull`: mixture membership is convex-hull membership.
* `isMixture_iff_scores_allow_empty`: exact support inequalities, allowing empty types.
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

/-- The score of a vector under a linear test. -/
def dot (w x : J → ℝ) : ℝ := ∑ j, w j * x j

/-- A single probability distribution represents every coordinate. -/
def IsMixture (v : T → J → ℝ) (p : J → ℝ) : Prop :=
  ∃ d : FinDist T, ∀ j, p j = ∑ t, d.pmf t * v t j

omit [Fintype J] in
/-- Finite probability weights give exactly the convex hull of the dictionary. -/
lemma isMixture_iff_mem_convexHull (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ p ∈ convexHull ℝ (Set.range v) := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    apply mem_convexHull_of_exists_fintype d.pmf v d.nonneg d.sum_one
      (fun t => Set.mem_range_self t)
    ext j
    simpa using (hd j).symm
  · intro hp
    rw [convexHull_range_eq_exists_affineCombination] at hp
    obtain ⟨s, a, ha, hsum, hp⟩ := hp
    let d : FinDist T := ⟨fun t => if t ∈ s then a t else 0, by
      constructor
      · intro t
        dsimp only
        split_ifs with ht
        · exact ha t ht
        · exact le_rfl
      · simpa using hsum⟩
    refine ⟨d, fun j => ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hp
    have hpj := congrFun hp j
    change p j = ∑ t, (if t ∈ s then a t else 0) * v t j
    simpa [Finset.sum_apply, ite_mul] using hpj.symm

/-- A continuous linear functional is represented by its coordinate weights. -/
lemma dual_eq_dot [DecidableEq J] (f : (J → ℝ) →L[ℝ] ℝ) (x : J → ℝ) :
    f x = dot (fun j => f (Pi.single j 1)) x := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  have hj : Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : j = k <;> simp [h]
  rw [hj, map_smul]
  simp [mul_comm]

/-- Exact finite H/V equivalence, with an attained support bound. -/
theorem isMixture_iff_forall_exists_dot_ge [Nonempty T]
    (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∀ w : J → ℝ, ∃ t : T, dot w p ≤ dot w (v t) := by
  classical
  constructor
  · rintro ⟨d, hd⟩ w
    by_contra hn
    push Not at hn
    have hscore : dot w p = ∑ t, d.pmf t * dot w (v t) := by
      simp_rw [dot, hd, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      ring
    obtain ⟨t₀, ht₀⟩ := d.exists_pmf_pos
    have hlt : (∑ t, d.pmf t * dot w (v t)) < ∑ t, d.pmf t * dot w p := by
      apply Finset.sum_lt_sum
      · intro t _
        exact mul_le_mul_of_nonneg_left (hn t).le (d.nonneg t)
      · exact ⟨t₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn t₀) ht₀⟩
    rw [← Finset.sum_mul, d.sum_one, one_mul, ← hscore] at hlt
    exact (lt_irrefl _ hlt)
  · intro h
    rw [isMixture_iff_mem_convexHull]
    by_contra hp
    obtain ⟨f, a, hfa, hap⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range v))
      ((Set.finite_range v).isClosed_convexHull ℝ) hp
    obtain ⟨t, ht⟩ := h (fun j => f (Pi.single j 1))
    rw [← dual_eq_dot, ← dual_eq_dot] at ht
    exact (not_le_of_gt ((hfa (v t) (subset_convexHull ℝ _ (Set.mem_range_self t))).trans hap)) ht

/-- If a restricted dictionary is empty, even the zero score has no supporting type. -/
theorem isMixture_iff_scores_allow_empty {T J : Type*} [Fintype T] [Fintype J]
    (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∀ w : J → ℝ, ∃ t : T, dot w p ≤ dot w (v t) := by
  by_cases hr : Nonempty T
  · let _ := hr
    exact MathEconLib.Probability.FiniteMixture.isMixture_iff_forall_exists_dot_ge _ _
  · constructor
    · rintro ⟨μ, _⟩
      obtain ⟨r, _⟩ := μ.exists_pmf_pos
      exact (hr ⟨r⟩).elim
    · intro h
      obtain ⟨r, _⟩ := h 0
      exact (hr ⟨r⟩).elim

/-- Finite de Finetti coherence: mixture membership is equivalent to the absence
of stakes whose gain at the quoted vector is strictly positive in every dictionary
state. This is the finite betting interpretation used in Clark (1996); it also
allows an empty dictionary or coordinate type. -/
theorem isMixture_iff_noSureGain (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ¬ ∃ s : J → ℝ, ∀ t, 0 < dot s p - dot s (v t) := by
  classical
  rw [isMixture_iff_scores_allow_empty]
  simp only [not_exists, not_forall, sub_pos, not_lt]

/-- The maximum score over the nonempty finite dictionary. -/
noncomputable def supportValue [Nonempty T] (v : T → J → ℝ) (w : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t => dot w (v t))

/-- The attained-bound and maximum formulations are equivalent. -/
lemma le_supportValue_iff [Nonempty T] (v : T → J → ℝ) (p w : J → ℝ) :
    dot w p ≤ supportValue v w ↔ ∃ t, dot w p ≤ dot w (v t) := by
  classical
  simp [supportValue, Finset.le_sup'_iff]

/-- Exact finite H/V equivalence in maximum-support form. -/
theorem isMixture_iff_forall_dot_le_supportValue [Nonempty T]
    (v : T → J → ℝ) (p : J → ℝ) :
    IsMixture v p ↔ ∀ w, dot w p ≤ supportValue v w := by
  simp_rw [le_supportValue_iff]
  exact isMixture_iff_forall_exists_dot_ge v p


end MathEconLib.Probability.FiniteMixture
