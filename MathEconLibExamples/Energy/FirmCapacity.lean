/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Firm capacity under an unserved energy budget

A planner purchases the same dependable MW in each scenario. Net load is demand
less available supply before the purchase and may be negative. Weights are expected
hours, so the shortfall budget is in MWh. Scenarios can encode correlated outages
and renewable output. There are no delivery constraints or intertemporal transfers.

Every group of hours gives a lower bound on required MW. One group attains the
minimum. A feasible plan and a matching group therefore certify the answer without
enumerating subsets. This is an energy criterion, not a bound on outage frequency.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity

variable {ι : Type*} [Fintype ι]

/-- Expected unserved energy after purchasing k dependable MW. -/
def unserved (w d : ι → ℝ) (k : ℝ) : ℝ := ∑ i, w i * max (d i - k) 0

/-- Capacity implied by charging the entire shortfall allowance to one group.
A group with zero weight returns zero by the convention for real division. -/
def required {α : Type*} (w d : α → ℝ) (b : ℝ) (s : Finset α) : ℝ :=
  ((∑ i ∈ s, w i * d i) - b) / ∑ i ∈ s, w i

variable {w d : ι → ℝ} {b k : ℝ}

/-- Every group provides a lower bound, including groups containing surplus hours. -/
theorem required_le (hw : ∀ i, 0 ≤ w i) (hk : 0 ≤ k) (h : unserved w d k ≤ b)
    (s : Finset ι) : required w d b s ≤ k := by
  unfold required
  rcases (Finset.sum_nonneg (s := s) fun i _ ↦ hw i).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact hk
  rw [div_le_iff₀ hp, mul_comm k, Finset.sum_mul]
  have hl : ∑ i ∈ s, (w i * d i - w i * k) ≤ unserved w d k := by
    refine le_trans (Finset.sum_le_sum (g := fun i ↦ w i * max (d i - k) 0) ?_) ?_
    · intro i _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun i _ _ ↦ mul_nonneg (hw i) (le_max_right _ _)
  rw [Finset.sum_sub_distrib] at hl
  linarith only [hl, h]

/-- Checking the group of hours still short at k suffices for feasibility. -/
theorem unserved_le_of_tail (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b)
    (h : required w d b (Finset.univ.filter fun i ↦ k < d i) ≤ k) :
    unserved w d k ≤ b := by
  let s := Finset.univ.filter fun i ↦ k < d i
  have he : unserved w d k = ∑ i ∈ s, w i * (d i - k) := by
    unfold unserved
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split
    · next hi => rw [max_eq_left (sub_nonneg.mpr hi.le)]
    · next hi => rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi)), mul_zero]
  rw [he]
  rcases (Finset.sum_nonneg (s := s) fun i _ ↦ hw i).eq_or_lt with hz | hp
  · have hz' := (Finset.sum_eq_zero_iff_of_nonneg (s := s) (fun i _ ↦ hw i)).mp hz.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hz' i hi, zero_mul]]
    exact hb
  change required w d b s ≤ k at h
  unfold required at h
  rw [div_le_iff₀ hp, mul_comm k, Finset.sum_mul] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

/-- A single group certifies the exact threshold for all nonnegative purchases.
The empty group supplies the zero lower bound even on an empty horizon. -/
theorem exists_threshold (hw : ∀ i, 0 ≤ w i) (d : ι → ℝ) (hb : 0 ≤ b) :
    ∃ s : Finset ι, 0 ≤ required w d b s ∧
      ∀ k : ℝ, 0 ≤ k → (unserved w d k ≤ b ↔ required w d b s ≤ k) := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ.powerset (required w d b)
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have bound (t : Finset ι) := hs t (Finset.mem_powerset.mpr (Finset.subset_univ _))
  refine ⟨s, by simpa [required] using bound ∅, fun k hk ↦ ⟨fun h ↦ required_le hw hk h s, ?_⟩⟩
  exact fun h ↦ unserved_le_of_tail hw hb ((bound _).trans h)

/-- At a nonnegative unit price the same group gives the minimum expenditure.
The threshold purchase itself meets both constraints whenever the budget suffices. -/
theorem exists_minimum_budget (hw : ∀ i, 0 ≤ w i) (d : ι → ℝ) (hb : 0 ≤ b)
    {price : ℝ} (hp : 0 ≤ price) :
    ∃ s : Finset ι, ∀ money : ℝ,
      (∃ k : ℝ, 0 ≤ k ∧ unserved w d k ≤ b ∧ price * k ≤ money) ↔
        price * required w d b s ≤ money := by
  obtain ⟨s, hs, h⟩ := exists_threshold hw d hb
  refine ⟨s, fun money ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, he, hm⟩
    exact (mul_le_mul_of_nonneg_left ((h k hk).mp he) hp).trans hm
  · exact fun hm ↦ ⟨_, hs, (h _ hs).mpr le_rfl, hm⟩

/-- Two one-hour periods with net loads 10 and 2 MW and a 3 MWh allowance.
The whole horizon suggests only 4.5 MW. The peak hour alone certifies 7 MW. -/
example (k : ℝ) (hk : 0 ≤ k) :
    unserved (fun _ ↦ 1) (fun i : Bool ↦ if i then 10 else 2) k ≤ 3 ↔ 7 ≤ k := by
  constructor
  · intro h
    have ht := required_le (fun _ ↦ zero_le_one) hk h {true}
    norm_num [required] at ht
    exact ht
  · intro h
    have h1 : max (10 - k) 0 ≤ 3 := max_le (by linarith) (by norm_num)
    have h2 : max (2 - k) 0 = 0 := max_eq_right (by linarith)
    simpa [unserved, show (Finset.univ : Finset Bool) = {true, false} by decide, h2] using h1

end MathEconLibExamples.FirmCapacity
