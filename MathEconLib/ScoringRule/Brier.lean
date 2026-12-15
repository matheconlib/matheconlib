/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.ScoringRule.Finite

/-!
# The Brier score

The Brier reward on a finite discrete outcome space pays twice the probability assigned to the
realized outcome minus the sum of squared reported probabilities. The expected gain from reporting
truthfully is the sum of the squared differences between the true and reported probabilities.
It is positive for distinct laws, so Brier is strictly proper on the full probability simplex.
-/

@[expose] public noncomputable section

open BigOperators MeasureTheory MathEconLib.Probability

namespace MathEconLib.ScoringRule

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- The Brier reward for a finite probability law and a realized outcome. -/
def brier : ScoringRule (Set.univ : Set (ProbabilityMeasure Ω)) := fun Q y ↦
  let q := ProbabilityMeasure.equivStdSimplex Q.val
  2 * q y - ∑ z, q z ^ 2

/-- The Brier reward is twice the reported mass of the realized outcome minus the squared masses
of all outcomes summed together. -/
theorem brier_apply (Q : (Set.univ : Set (ProbabilityMeasure Ω))) (y : Ω) :
    brier Q y = 2 * (ProbabilityMeasure.equivStdSimplex Q.val) y -
      ∑ z, (ProbabilityMeasure.equivStdSimplex Q.val) z ^ 2 :=
  rfl

omit [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] in
private theorem sum_mul_brier (p q : FinDist Ω) :
    (∑ y, p y * (2 * q y - ∑ z, q z ^ 2)) =
      (∑ y, p y * (2 * q y)) - ∑ z, q z ^ 2 := by
  have hp : ∑ y, p y = 1 := p.sum_one
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hp, one_mul]

/-- The Brier regret equals the squared Euclidean distance between the true and reported masses. -/
theorem brier_regret (P Q : (Set.univ : Set (ProbabilityMeasure Ω))) :
    brier.regret P Q =
      ∑ y, ((ProbabilityMeasure.equivStdSimplex P.val) y -
        (ProbabilityMeasure.equivStdSimplex Q.val) y) ^ 2 := by
  simp only [regret, truthfulScore, expectedScore_eq_sum, brier_apply, sum_mul_brier,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- The Brier reward is strictly proper on the full simplex of finite probability laws. -/
theorem brier_isStrictlyProper : (brier (Ω := Ω)).IsStrictlyProper := by
  apply (brier (Ω := Ω)).isStrictlyProper_iff_sum.mpr
  intro P Q hQP
  have hne : ∃ y, (ProbabilityMeasure.equivStdSimplex P.val) y ≠
      (ProbabilityMeasure.equivStdSimplex Q.val) y := by
    by_contra! h
    apply hQP
    exact Subtype.ext (ProbabilityMeasure.equivStdSimplex.injective (FinDist.ext _ _ h).symm)
  obtain ⟨y, hy⟩ := hne
  have hpos : 0 < brier.regret P Q := by
    rw [brier_regret]
    exact Finset.sum_pos' (fun z _ ↦ sq_nonneg _) ⟨y, Finset.mem_univ y,
      sq_pos_of_ne_zero (sub_ne_zero.mpr hy)⟩
  simpa only [truthfulScore, expectedScore_eq_sum] using (sub_pos.mp hpos)

end MathEconLib.ScoringRule
