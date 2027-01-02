/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sizing a battery for intermittent renewable generation

Choose capacity before seeing the joint weather scenario. An empty battery takes otherwise
curtailed generation, then displaces backup power in the next period. Both quantities are
in whole modules. There is no loss, resale, residual value or separate power constraint.
With nonnegative savings, delivering as much as possible is weakly optimal.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.RenewableStorage

open MathEconLib MathEconLib.Preferences MathEconLib.Probability

variable {S : Type*} [Fintype S] (d : FinDist S) (supply gap : S → ℕ) (price : S → ℝ)
  (cost : ℝ)

/-- Delivered energy is limited by capacity, renewable surplus and subsequent shortfall. -/
def delivered (k a b : ℕ) : ℕ := min k (min a b)

/-- Expected backup savings less the cost of installing k modules. -/
def net (k : ℕ) : ℝ :=
  d.expect (fun s ↦ price s * delivered k (supply s) (gap s)) - cost * k

/-- The next module pays only in scenarios with enough surplus and enough later demand. -/
def benefit (k : ℕ) : ℝ :=
  d.expect fun s ↦ if k < supply s ∧ k < gap s then price s else 0

/-- The benefit of one more module depends on a joint event. -/
theorem increment (k : ℕ) :
    net d supply gap price cost (k + 1) - net d supply gap price cost k =
      benefit d supply gap price k - cost := by
  have h (s : S) :
      price s * (delivered (k + 1) (supply s) (gap s) : ℝ) -
        price s * (delivered k (supply s) (gap s) : ℝ) =
        if k < supply s ∧ k < gap s then price s else 0 := by
    unfold delivered
    simp only [← lt_min_iff]
    split
    · rename_i ht
      rw [min_eq_left (Nat.succ_le_of_lt ht), min_eq_left ht.le, Nat.cast_succ]
      ring
    · rename_i ht
      rw [min_eq_right ((le_of_not_gt ht).trans (Nat.le_succ _)),
        min_eq_right (le_of_not_gt ht), sub_self]
  have he := congrArg d.expect (funext h)
  rw [FinDist.expect_sub] at he
  unfold net benefit
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [he]

/-- Larger batteries have weakly smaller marginal benefits even with correlated prices. -/
theorem benefit_antitone (hp : ∀ s, 0 ≤ price s) : Antitone (benefit d supply gap price) := by
  intro i j hij
  apply d.expect_mono
  intro s
  split
  · rename_i h
    rw [ite_eq_left ⟨hij.trans_lt h.1, hij.trans_lt h.2⟩]
  · split
    · exact hp s
    · exact le_rfl

/-- Local purchase and removal tests certify all globally optimal sizes.
At zero there is no removal test. Equality allows more than one maximizer. -/
theorem optimal_iff (hp : ∀ s, 0 ≤ price s) (k : ℕ) :
    k ∈ Choice.maximizers (Preference.ofUtility (net d supply gap price cost)) Set.univ ↔
      benefit d supply gap price k ≤ cost ∧
        (∀ j, k = j + 1 → cost ≤ benefit d supply gap price j) := by
  rw [Choice.mem_maximizers_ofUtility]
  have inc := increment d supply gap price cost
  have anti := benefit_antitone d supply gap price hp
  let f := net d supply gap price cost
  constructor
  · rintro ⟨_, h⟩
    constructor
    · have he : f (k + 1) ≤ f k := h (Set.mem_univ _)
      exact sub_nonpos.mp ((inc k).symm.trans_le (sub_nonpos.mpr he))
    · rintro j rfl
      have he : f j ≤ f (j + 1) := h (Set.mem_univ _)
      exact sub_nonneg.mp ((sub_nonneg.mpr he).trans_eq (inc j))
  · rintro ⟨hu, hl⟩
    refine ⟨Set.mem_univ _, fun j _ ↦ ?_⟩
    change f j ≤ f k
    rcases le_total k j with h | h
    · induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        exact le_trans (sub_nonpos.mp ((inc i).trans_le
          (sub_nonpos.mpr ((anti hi).trans hu)))) (ih (Set.mem_univ _))
    · have rising : ∀ i < k, f i ≤ f (i + 1) := by
        intro i hi
        have hcost : cost ≤ benefit d supply gap price i := by
          cases k with
          | zero => exact (Nat.not_lt_zero _ hi).elim
          | succ t => exact (hl t rfl).trans (anti (Nat.le_of_lt_succ hi))
        exact sub_nonneg.mp ((sub_nonneg.mpr hcost).trans_eq (inc i).symm)
      have aux : ∀ t, j ≤ t → t ≤ k → f j ≤ f t := by
        intro t hj
        induction t, hj using Nat.le_induction with
        | base => exact fun _ ↦ le_rfl
        | succ i _ ih =>
          intro hi
          exact (ih (Nat.le_of_succ_le hi)).trans (rising i hi)
      exact aux k h le_rfl

/-- For a nonnegative module price the first size where expansion no longer pays
is optimal, even if redundant modules are free. -/
theorem exists_optimal (hp : ∀ s, 0 ≤ price s) (hc : 0 ≤ cost) :
    ∃ k, k ∈ Choice.maximizers (Preference.ofUtility (net d supply gap price cost)) Set.univ ∧
      ∀ j < k, cost < benefit d supply gap price j := by
  classical
  have hex : ∃ k, benefit d supply gap price k ≤ cost := by
    let K := Finset.univ.sup supply
    have hK (s : S) : supply s ≤ K := Finset.le_sup (f := supply) (Finset.mem_univ s)
    refine ⟨K, ?_⟩
    simp [benefit, fun s ↦ (hK s).not_gt, FinDist.expect_const, hc]
  have hmin : ∀ j < Nat.find hex, cost < benefit d supply gap price j :=
    fun _ hj ↦ lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨Nat.find hex, (optimal_iff d supply gap price cost hp _).mpr
    ⟨Nat.find_spec hex, fun j hj ↦ (hmin j ?_).le⟩, hmin⟩
  rw [hj]
  exact Nat.lt_succ_self _

/-- Surplus and shortfall each have the same fair binary marginal in both cases.
Matching the high outcomes saves 50 in expectation. Pairing them oppositely saves zero. -/
example :
    let a : Bool → ℕ := fun s ↦ if s then 1 else 0
    benefit FinDist.uniform a a (fun _ ↦ 100) 0 = 50 ∧
    benefit FinDist.uniform a (fun s ↦ a (!s)) (fun _ ↦ 100) 0 = 0 := by
  norm_num [benefit, FinDist.expect_eq_sum, FinDist.uniform_pmf,
    show (Finset.univ : Finset Bool) = {true, false} by decide]

end MathEconLibExamples.RenewableStorage
