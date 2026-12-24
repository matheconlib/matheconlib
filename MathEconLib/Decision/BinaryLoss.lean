/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Information

/-!
# Value lost by pooling reports in a binary decision

For a fixed payoff problem, each coarse report forces the decision maker to give up the
smaller of the two aggregate gains from choosing opposite actions. Ties and reports of
zero probability cannot witness strict loss. This specializes the Blackwell comparison
in `MathEconLib.Decision.Information` (Blackwell, 1953, doi:10.1214/aoms/1177729032).
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

private theorem binaryMax (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ false))
      (Finset.le_sup' f (Finset.mem_univ true))

/-- At each output the loss is the smaller of the gains forgone by always choosing
false or always choosing true among reports mapped to that output. -/
theorem decisionValue_sub_garble_eq_sum_min (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) :
    decisionValue π P u - decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u =
      ∑ z, min
        (∑ y, (M y).pmf z * max (signalPayoff π P u y true - signalPayoff π P u y false) 0)
        (∑ y, (M y).pmf z * max (signalPayoff π P u y false - signalPayoff π P u y true) 0) := by
  have h : decisionValue π P u = ∑ z, ∑ y, (M y).pmf z *
      max (signalPayoff π P u y false) (signalPayoff π P u y true) := by
    rw [Finset.sum_comm]
    simp_rw [decisionValue, binaryMax, ← Finset.sum_mul, FinDist.sum_one, one_mul]
  rw [h, decisionValue, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [binaryMax, signalPayoff_garble, signalPayoff_garble, ← min_sub_sub_left]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, ← max_sub_sub_right, sub_self]
  simp only [max_comm]

private theorem gain_pos (M : Y → FinDist Z) (z : Z) (f g : Y → ℝ) :
    0 < ∑ y, (M y).pmf z * max (f y - g y) 0 ↔
      ∃ y, 0 < (M y).pmf z ∧ g y < f y := by
  rw [Finset.sum_pos_iff_of_nonneg fun y _ ↦ mul_nonneg ((M y).nonneg z) (le_max_right _ _)]
  simp only [Finset.mem_univ, true_and, mul_pos_iff, lt_max_iff, lt_self_iff_false,
    or_false, sub_pos, not_lt.mpr (le_max_right _ (0 : ℝ)), and_false]

/-- Strict loss occurs exactly when a common output pools two reports with opposite
strictly preferred actions. The payoff comparisons already include report probability. -/
theorem decisionValue_garble_lt_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : Bool → Θ → ℝ) (M : Y → FinDist Z) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u < decisionValue π P u ↔
      ∃ z, (∃ y, 0 < (M y).pmf z ∧ signalPayoff π P u y false < signalPayoff π P u y true) ∧
        (∃ y, 0 < (M y).pmf z ∧ signalPayoff π P u y true < signalPayoff π P u y false) := by
  rw [← sub_pos, decisionValue_sub_garble_eq_sum_min, Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and, lt_min_iff, gain_pos]
  · intro z _
    apply le_min <;> exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg ((M y).nonneg z) (le_max_right _ _)

end MathEconLib.Decision
