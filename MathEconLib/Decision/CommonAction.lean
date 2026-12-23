/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Information

/-!
# When pooling reports preserves decision value

For a fixed decision problem, each coarse report must admit one action optimal at
every fine report that can generate it. The condition allows ties, random garblings
and null reports. It concerns equality for this payoff alone, without requiring
that the original experiment can be recovered.

This is an equality criterion for the forward Blackwell comparison of
`MathEconLib.Decision.Information` (Blackwell, 1953, doi:10.1214/aoms/1177729032).
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

/-- Relative to the fine optimum, the loss of any coarse rule is its sum of regrets
on fine reports, weighted by the probabilities of the transitions to coarse reports. -/
theorem decisionValue_sub_rulePayoff_garble (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (M : Y → FinDist Z) (rule : Z → A) :
    decisionValue π P u - rulePayoff π (fun θ ↦ FinDist.finMixture (P θ) M) u rule =
      ∑ z, ∑ y, (M y).pmf z * (Finset.univ.sup' Finset.univ_nonempty
        (signalPayoff π P u y) - signalPayoff π P u y (rule z)) := by
  rw [rulePayoff_eq_sum]
  simp_rw [signalPayoff_garble, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, FinDist.sum_one, one_mul]
  rfl

/-- A garbling preserves value iff each coarse output admits a common optimal action
for all fine reports sent there with positive probability. A null fine report has
zero joint payoff for all actions, so imposes no constraint. -/
theorem decisionValue_garble_eq_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (M : Y → FinDist Z) :
    decisionValue π (fun θ ↦ FinDist.finMixture (P θ) M) u = decisionValue π P u ↔
      ∀ z, ∃ a, ∀ y, 0 < (M y).pmf z → ∀ b, signalPayoff π P u y b ≤ signalPayoff π P u y a := by
  let Q := fun θ ↦ FinDist.finMixture (P θ) M
  have bound (y : Y) (a : A) := Finset.le_sup' (signalPayoff π P u y) (Finset.mem_univ a)
  constructor
  · intro heq
    obtain ⟨rule, hr⟩ := exists_rulePayoff_eq_decisionValue π Q u
    have h := decisionValue_sub_rulePayoff_garble π P u M rule
    rw [hr, heq, sub_self] at h
    have hn (z : Z) (y : Y) := mul_nonneg ((M y).nonneg z) (sub_nonneg.mpr (bound y (rule z)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      Finset.sum_nonneg fun y _ ↦ hn z y).mp h.symm
    intro z
    refine ⟨rule z, ?_⟩
    intro y hy b
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn z i).mp
      (hz z (Finset.mem_univ z)) y (Finset.mem_univ y)
    exact (bound y b).trans_eq (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hy.ne'))
  · intro h
    choose rule hr using h
    apply le_antisymm (decisionValue_garble_le π P u M)
    apply le_trans _ (rulePayoff_le_decisionValue π Q u rule)
    apply le_of_eq
    rw [← sub_eq_zero, decisionValue_sub_rulePayoff_garble]
    refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rcases ((M y).nonneg z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    · rw [le_antisymm (Finset.sup'_le _ _ fun b _ ↦ hr z y hz b) (bound y (rule z)),
        sub_self, mul_zero]

end MathEconLib.Decision
