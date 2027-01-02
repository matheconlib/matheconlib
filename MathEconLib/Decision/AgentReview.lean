/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# Human review of delegated tasks

A computer-use agent observes a report before executing a task. Human review instead of
execution changes the principal's payoff by `gain ω`, net of review costs. A policy gives
the probability of review given the report. Each review uses one slot. The budget limits
expected slot use per task. The benchmark sees the state and faces no slot constraint.

`exists_review_iff` characterizes attainment of this benchmark. A report cannot pool strict
gains and strict losses on the support. Every report with a supported strict gain requires
certain review, even on tied tasks sharing that report. For example, if two equally likely
invoices have gains 2 and 0, a common report requires one slot per invoice on average, while
distinct reports require only half a slot. `required_mono` gives the general refinement result.

Related background on rejection decisions is C. K. Chow (1970), “On Optimum Recognition
Error and Reject Tradeoff,” IEEE Transactions on Information Theory 16(1), 41–46.
Here review may itself be imperfect and its incremental payoff is supplied directly.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Decision.AgentReview

variable {Ω S T : Type*} [Fintype Ω] (d : FinDist Ω) (report : Ω → S) (gain : Ω → ℝ)

/-- Review exactly those reports that can arise with a strict benefit on the support. -/
noncomputable def required (s : S) : ℝ := by
  classical
  exact if ∃ ω, 0 < d.pmf ω ∧ report ω = s ∧ 0 < gain ω then 1 else 0

/-- A randomized decision cannot improve on the statewise best action. -/
private theorem review_le (x p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * x ≤ max x 0 := by
  rcases le_total x 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.1 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h hp.2).trans (le_max_left _ _)

/-- Equality in expectation forces the best action at every positive-mass state. -/
theorem optimal_on_support (r : S → ℝ) (hr : ∀ s, r s ∈ Set.Icc (0 : ℝ) 1)
    (he : d.expect (fun ω ↦ r (report ω) * gain ω) = d.expect (fun ω ↦ max (gain ω) 0))
    {ω : Ω} (hω : 0 < d.pmf ω) :
    (0 < gain ω → r (report ω) = 1) ∧ (gain ω < 0 → r (report ω) = 0) := by
  have hz : ∑ a, d.pmf a * (max (gain a) 0 - r (report a) * gain a) = 0 := by
    have h := sub_eq_zero.mpr he.symm
    rw [← FinDist.expect_sub, FinDist.expect_eq_sum] at h
    simpa only [smul_eq_mul] using h
  have hn : ∀ a ∈ Finset.univ, 0 ≤ d.pmf a * (max (gain a) 0 - r (report a) * gain a) :=
    fun a _ ↦ mul_nonneg (d.nonneg a) (sub_nonneg.mpr (review_le _ _ (hr _)))
  have h := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz ω (Finset.mem_univ ω)
  have eq := (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hω.ne')).symm
  constructor
  · intro pos
    rw [max_eq_left pos.le] at eq
    exact mul_right_cancel₀ pos.ne' (eq.trans (one_mul _).symm)
  · intro neg
    rw [max_eq_right neg.le] at eq
    exact (mul_eq_zero.mp eq).resolve_right neg.ne

/-- A report policy can attain full-information value within budget exactly when no supported
report pools opposite strict signs and the mass of all reports requiring review fits. -/
theorem exists_review_iff (budget : ℝ) :
    (∃ r : S → ℝ, (∀ s, r s ∈ Set.Icc (0 : ℝ) 1) ∧
      d.expect (fun ω ↦ r (report ω)) ≤ budget ∧
      d.expect (fun ω ↦ r (report ω) * gain ω) = d.expect (fun ω ↦ max (gain ω) 0)) ↔
    (∀ a b, 0 < d.pmf a → 0 < d.pmf b → report a = report b → 0 < gain a → 0 ≤ gain b) ∧
      d.expect (fun ω ↦ required d report gain (report ω)) ≤ budget := by
  classical
  constructor
  · rintro ⟨r, hr, hb, he⟩
    have opt (a : Ω) (ha : 0 < d.pmf a) := optimal_on_support d report gain r hr he ha
    constructor
    · intro a b ha hb' hab pa
      apply le_of_not_gt
      intro nb
      have h := (opt a ha).1 pa
      rw [hab, (opt b hb').2 nb] at h
      exact zero_ne_one h
    · refine le_trans (d.expect_mono _ _ ?_) hb
      intro ω
      unfold required
      split
      · next h =>
          obtain ⟨a, ha, eq, pa⟩ := h
          rw [← eq, (opt a ha).1 pa]
      · exact (hr _).1
  · rintro ⟨sep, hb⟩
    refine ⟨required d report gain, ?_, hb, le_antisymm ?_ ?_⟩
    · intro s
      unfold required
      split <;> simp
    · apply d.expect_mono
      intro ω
      apply review_le
      unfold required
      split <;> simp
    · apply d.expect_mono_of_support
      intro ω hω
      have pos := (Finset.mem_filter.mp hω).2
      unfold required
      split
      · next h =>
          obtain ⟨a, ha, eq, pa⟩ := h
          rw [max_eq_left (sep a ω ha pos eq pa), one_mul]
      · next h =>
          have hn : gain ω ≤ 0 := le_of_not_gt fun hg ↦ h ⟨ω, pos, rfl, hg⟩
          rw [max_eq_right hn, zero_mul]

/-- Revealing more information weakly reduces the mass of reports requiring review.
This comparison also holds when the coarser benchmark is unattainable. -/
theorem required_mono (coarsen : S → T) :
    d.expect (fun ω ↦ required d report gain (report ω)) ≤
      d.expect (fun ω ↦ required d (coarsen ∘ report) gain (coarsen (report ω))) := by
  classical
  apply d.expect_mono
  intro ω
  unfold required
  split
  · next h =>
      obtain ⟨a, ha, eq, pa⟩ := h
      rw [ite_eq_left ⟨a, ha, congrArg coarsen eq, pa⟩]
  · split <;> simp

end MathEconLib.Decision.AgentReview
