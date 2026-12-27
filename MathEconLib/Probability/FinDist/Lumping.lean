/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.RewardVariance

/-!
# Exact aggregation of Markov reward models

A state classification preserves every terminal test of accumulated class
rewards exactly when each transition row pushes forward to the proposed
class transition. Two dates and one binary reward per destination suffice
to certify the entire family, including tail probabilities.
-/

namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
  {P : α → FinDist α} {Q : β → FinDist β} {π : α → β}

@[expose] public noncomputable section

/-- Strong lumpability for a specified class kernel, including transient states. -/
def LumpsTo (P : α → FinDist α) (π : α → β) (Q : β → FinDist β) : Prop :=
  ∀ i, (P i).map π = Q (π i)

/-- Expected terminal test of the sum of n departure-state rewards with initial z. -/
def rewardTest (P : α → FinDist α) (r : α → ℝ) (test : ℝ → ℝ) : ℕ → α → ℝ → ℝ
  | 0, _, z => test z
  | n + 1, i, z => (P i).expect fun j ↦ rewardTest P r test n j (z + r i)

/-- Every class-measurable reward has the same cumulative distribution.
Choose a threshold indicator to price a reserve shortfall. -/
theorem LumpsTo.test (h : LumpsTo P π Q) (r : β → ℝ) (test : ℝ → ℝ)
    (n : ℕ) (i : α) (z : ℝ) :
    rewardTest P (r ∘ π) test n i z = rewardTest Q r test n (π i) z := by
  induction n generalizing i z with
  | zero => rfl
  | succ n ih =>
    rw [rewardTest, rewardTest, ← h i, expect_map]
    exact congrArg (P i).expect (funext fun j ↦ ih j _)

/-- Aggregate the starting distribution once, with no stationarity assumption. -/
theorem LumpsTo.initial (h : LumpsTo P π Q) (μ : FinDist α)
    (r : β → ℝ) (test : ℝ → ℝ) (n : ℕ) :
    μ.expect (fun i ↦ rewardTest P (r ∘ π) test n i 0) =
      (μ.map π).expect (fun k ↦ rewardTest Q r test n k 0) := by
  rw [expect_map]
  exact congrArg μ.expect (funext fun i ↦ h.test r test n i 0)

/-- A finite diagnostic. Matching the expected number of visits to each
class in the first two dates, from each state, forces exact aggregation. -/
theorem lumpsTo_iff_two_dates :
    LumpsTo P π Q ↔ ∀ (i : α) (b : β),
      rewardTest P ((fun k ↦ if k = b then (1 : ℝ) else 0) ∘ π) id 2 i 0 =
      rewardTest Q (fun k ↦ if k = b then 1 else 0) id 2 (π i) 0 := by
  constructor
  · intro h i b
    exact h.test _ _ _ _ _
  · intro h i
    apply FinDist.ext
    intro b
    let f := fun k ↦ if k = b then (1 : ℝ) else 0
    have mass (d : FinDist β) : d.expect f = d.pmf b := by
      simp [f, expect_eq_sum, smul_eq_mul]
    rw [← mass, ← mass, expect_map]
    have e : rewardTest P (f ∘ π) id 2 i 0 = rewardTest Q f id 2 (π i) 0 := h i b
    simp only [rewardTest, id_eq, expect_const, zero_add, expect_const_add] at e
    exact add_left_cancel e

/-- Conversely, failure of even one row has a two-date binary witness. -/
theorem not_lumpsTo_iff :
    ¬ LumpsTo P π Q ↔ ∃ (i : α) (b : β),
      rewardTest P ((fun k ↦ if k = b then (1 : ℝ) else 0) ∘ π) id 2 i 0 ≠
      rewardTest Q (fun k ↦ if k = b then 1 else 0) id 2 (π i) 0 := by
  simp only [lumpsTo_iff_two_dates, not_forall]

/-- Project the stationary law to the reduced chain. -/
theorem LumpsTo.stationary (h : LumpsTo P π Q) {μ : FinDist α}
    (stat : finMixture μ P = μ) : finMixture (μ.map π) Q = μ.map π := by
  apply FinDist.ext
  intro b
  let f := fun k ↦ if k = b then (1 : ℝ) else 0
  have mass (d : FinDist β) : d.expect f = d.pmf b := by
    simp [f, expect_eq_sum, smul_eq_mul]
  rw [← mass, ← mass, expect_finMixture, expect_map, expect_map]
  change μ.expect (fun i ↦ (Q (π i)).expect f) = _
  simp only [← h _, expect_map]
  rw [← expect_finMixture, stat]

/-- The smaller model also computes the original stationary variance rate. -/
theorem LumpsTo.variance_rate (h : LumpsTo P π Q) {μ : FinDist α}
    (stat : finMixture μ P = μ) {r v : β → ℝ}
    (hv : ∀ k, 0 < (μ.map π).pmf k → r k + ((Q k).expect v - v k) = 0) :
    Filter.Tendsto (fun n : ℕ ↦ μ.expect
      (fun i ↦ rewardTest P (r ∘ π) (fun z ↦ z ^ 2) n i 0) / n) Filter.atTop
      (nhds ((μ.map π).expect fun k ↦ (Q k).expect fun j ↦ (v j - (Q k).expect v) ^ 2)) := by
  simp only [h.initial]
  exact reward_variance_rate (h.stationary stat) hv (rewardTest Q r (fun z ↦ z ^ 2))
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Exact preservation of every terminal test is equivalent to row aggregation. -/
theorem lumpsTo_iff_all_tests :
    LumpsTo P π Q ↔ ∀ (r : β → ℝ) (test : ℝ → ℝ) (n : ℕ) (i : α),
      rewardTest P (r ∘ π) test n i 0 = rewardTest Q r test n (π i) 0 := by
  constructor
  · exact fun h r test n i ↦ h.test r test n i 0
  · intro all
    exact lumpsTo_iff_two_dates.mpr fun i b ↦ all _ id 2 i

end

end MathEconLib.Probability.FinDist
