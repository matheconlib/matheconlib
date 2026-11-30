/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.ObservableMixture
import Mathlib.Tactic.Ring

/-!
# Affine observations of finite mixtures

Affine observations preserve one common lottery across all coordinates.
Coordinate omission and grouping are special cases of the measurement matrix.
Observable membership is equivalent to a full mixture lifting the observation,
and to the support inequalities obtained by transposing observable weights.
All index types may be empty.

## References and provenance

The convex support argument is inherited from
`MathEconLib.Probability.FinDist.ObservableMixture`; see its reference to
R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton University Press.
[Publisher](https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf).
Only finite affine measurements are treated here.

Ported from Victor H. Aguiar's finite random-utility development,
module `FiniteAffineHV`.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.Probability.FiniteMixture.Affine

variable {I E K : Type*} [Fintype I] [Fintype E] [Fintype K]

/-- An affine measurement of a full event vector. -/
def observe (A : K → E → ℝ) (b : K → ℝ) (x : E → ℝ) : K → ℝ :=
  fun k => b k + ∑ e, A k e * x e

/-- Every observable score is a full-coordinate score with transposed weights,
plus the common affine offset. -/
lemma dot_observe (A : K → E → ℝ) (b w : K → ℝ) (x : E → ℝ) :
    FiniteMixture.dot w (observe A b x) = FiniteMixture.dot w b +
      FiniteMixture.dot (fun e => ∑ k, w k * A k e) x := by
  simp only [FiniteMixture.dot, observe, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Fintype K] in
/-- Affine observation commutes with mixing under the same probability law. -/
lemma observe_mixture (A : K → E → ℝ) (b : K → ℝ)
    (v : I → E → ℝ) (μ : FinDist I) :
    observe A b (fun e => ∑ i, μ.pmf i * v i e) =
      fun k => ∑ i, μ.pmf i * observe A b (v i) k := by
  funext k
  simp only [observe, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, μ.sum_one, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro e _
  ring

omit [Fintype K] in
/-- Observable mixture membership is exactly the existence of a full mixture
lifting the observation. The construction preserves the same distribution over
profiles in both directions; no separate lottery is chosen for each coordinate. -/
theorem isMixture_observe_iff (v : I → E → ℝ) (A : K → E → ℝ)
    (b y : K → ℝ) :
    FiniteMixture.IsMixture (fun i => observe A b (v i)) y ↔
      ∃ x : E → ℝ, FiniteMixture.IsMixture v x ∧ y = observe A b x := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨fun e => ∑ i, μ.pmf i * v i e, ⟨μ, fun _ => rfl⟩, ?_⟩
    rw [observe_mixture]
    exact funext hμ
  · rintro ⟨x, ⟨μ, hμ⟩, rfl⟩
    have hx : x = fun e => ∑ i, μ.pmf i * v i e := funext hμ
    refine ⟨μ, ?_⟩
    intro k
    rw [hx, observe_mixture]

/-- Exact observable H/V characterization, including an empty dictionary and
empty full or observed coordinate sets. Only transposed observable scores are
required; unobserved full-coordinate values are existentially completed. -/
theorem isMixture_observe_iff_scores (v : I → E → ℝ) (A : K → E → ℝ)
    (b y : K → ℝ) :
    FiniteMixture.IsMixture (fun i => observe A b (v i)) y ↔
      ∀ w : K → ℝ, ∃ i, FiniteMixture.dot w y ≤ FiniteMixture.dot w b +
        FiniteMixture.dot (fun e => ∑ k, w k * A k e) (v i) := by
  rw [FiniteMixture.isMixture_iff_scores_allow_empty]
  simp_rw [dot_observe]

end MathEconLib.Probability.FiniteMixture.Affine
