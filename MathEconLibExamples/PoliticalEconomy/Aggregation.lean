/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLibExamples.PoliticalEconomy.Hatred
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# From individual choices to the sender's payoff

Use the product of the search-cost and income laws to count actual voters in the
harmless state. A voter decides whether to investigate by comparing expected costs
under optimal protection. Her vote then depends on the transfer and on her posterior.

Edward L. Glaeser (2005), *The Political Economy of Hatred*, QJE 120(1), 45–86,
[DOI: 10.1162/0033553053327434](https://doi.org/10.1162/0033553053327434).
Section III.A, equation (2) in the author's October 26, 2004 draft.
-/

@[expose] public section
noncomputable section

open MathEconLib MeasureTheory Set

namespace MathEconLibExamples.Hatred.Election

variable (e : Election)

/-- An in-group voter of type (verification cost, income) votes for redistribution
after a false warning. Verification reveals the harmless state. -/
def proVoters (loss residual taxGap f : ℝ) : Set (ℝ × ℝ) :=
  {v | let p := posterior e.q f
       let checks := v.1 + p * min (e.r + residual) loss + (1 - p) * min e.r 0 <
         min (e.r + p * residual) (p * loss)
       0 < taxGap * (e.mean - v.2) -
         (if checks then 0 else p) * e.damage * (taxGap * e.base)}

/-- Independence makes the two rectangles for investigators and non-investigators
have product masses. Their weighted sum gives equation (2). -/
theorem support_eq_measure (outside : ℝ) {loss residual taxGap f : ℝ}
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    e.support outside (e.accepts f) f =
      (1 - e.weight) * outside + e.weight *
        ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
          (e.proVoters loss residual taxGap f) := by
  let t := searchCutoff e.q e.r f
  have hs : e.proVoters loss residual taxGap f =
      (Iio t ×ˢ Iio e.mean) ∪ (Ici t ×ˢ Iio (e.threshold f)) := by
    ext v
    simp only [proVoters, mem_ofPred_eq, search_iff e.q f e.r loss residual _ hr hu ht,
      vote_iff hg, mem_union, mem_prod, mem_Iio, mem_Ici, threshold, t]
    by_cases h : v.1 < searchCutoff e.q e.r f
    · simp [h, h.not_ge]
    simp [h, le_of_not_gt h]
  have hd : Disjoint (Iio t ×ˢ Iio e.mean) (Ici t ×ˢ Iio (e.threshold f)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le.mpr h₁.1) h₂.1
  have he (D : ValueDistribution) (x : ℝ) : (D : Measure ℝ).real (Iio x) = below D x := by
    rw [below, D.probAtLeast_eq_one_sub_measure_Iio, sub_sub_cancel]
  rw [hs, measureReal_union hd (measurableSet_Ici.prod measurableSet_Iio),
    measureReal_prod_prod, measureReal_prod_prod, ← compl_Iio, measureReal_compl measurableSet_Iio,
    probReal_univ, he, he, he, support, accepts, sub_sub_cancel]

/-- Fraction of candidate types who prefer fabrication when voters check and vote
according to their individual expected payoffs. -/
def supply (outside loss residual taxGap f : ℝ) : ℝ :=
  (e.cost : Measure ℝ).real
    {k | 1 - e.support outside 0 f <
      1 - ((1 - e.weight) * outside + e.weight *
        ((e.search : Measure ℝ).prod (e.income : Measure ℝ)).real
          (e.proVoters loss residual taxGap f)) - e.price * k}

/-- The cost cutoff reproduces the mass of types with a strict electoral incentive. -/
theorem response_eq_supply {loss residual taxGap f : ℝ} (outside : ℝ) (hp : 0 < e.price)
    (hr : 0 ≤ e.r) (hu : e.r ≤ posterior e.q f * (loss - residual))
    (ht : e.r ≤ loss - residual) (hg : 0 < taxGap) :
    e.response f = e.supply outside loss residual taxGap f := by
  rw [supply, ← e.support_eq_measure outside hr hu ht hg]
  simp_rw [e.fabricate_iff hp outside f, response, below,
    ValueDistribution.probAtLeast_eq_one_sub_measure_Iio, sub_sub_cancel]
  rfl

/-- Existence and uniqueness stated directly in terms of the individual decisions.
A sufficient uniform protection condition is to require protection to be worthwhile
even at the prior, the least credible warning. -/
theorem existsUnique_supply (h : e.Regular)
    [NullSingletonClass (e.search : Measure ℝ)] [NullSingletonClass (e.income : Measure ℝ)]
    [NullSingletonClass (e.cost : Measure ℝ)] (outside : ℝ) {loss residual taxGap : ℝ}
    (hprotect : e.r ≤ e.q * (loss - residual)) (hg : 0 < taxGap) :
    ∃! f, f ∈ Icc (0 : ℝ) 1 ∧ e.supply outside loss residual taxGap f = f := by
  have hl : 0 ≤ loss - residual := by nlinarith [h.protection, h.prior.1]
  have ht := hprotect.trans (mul_le_of_le_one_left hl h.prior.2)
  have he (f : ℝ) (hf : f ∈ Icc (0 : ℝ) 1) :
      e.response f = e.supply outside loss residual taxGap f := by
    have hp := posterior_antitone h.prior hf (right_mem_Icc.mpr zero_le_one) hf.2
    rw [show posterior e.q 1 = e.q by simp [posterior]] at hp
    exact e.response_eq_supply outside h.funds h.protection
      (hprotect.trans (mul_le_mul_of_nonneg_right hp hl)) ht hg
  obtain ⟨f, hf, hu⟩ := e.existsUnique_equilibrium h
  exact ⟨f, ⟨hf.1, (he f hf.1).symm.trans hf.2⟩, fun g h' ↦
    hu g ⟨h'.1, (he g h'.1).trans h'.2⟩⟩

end MathEconLibExamples.Hatred.Election
