/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.EmergencyTransfers

/-!
# Emergency transfer limits that depend on the shock

A transfer line can fail exactly when demand peaks. Pair each bill with the
limit available in the same state before taking regional maxima. The resulting
constant limits preserve the entire feasible set of initial stocks.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.StressTransfers

open RobustBankCapital EmergencyTransfers

variable {R S : Type*} [Fintype S] [Nonempty S] (d k : S → R → ℝ)

/-- Reduction in peak uncovered demand, before flooring stock at zero. -/
def credit (r : R) : ℝ := peak d r - peak (d - k) r

theorem credit_nonneg (hk : ∀ s r, 0 ≤ k s r) (r : R) : 0 ≤ credit d k r := by
  apply sub_nonneg.mpr
  obtain ⟨s, h⟩ := peak_eq (d - k) r
  rw [h]
  exact (sub_le_self _ (hk s r)).trans (le_peak d s r)

variable [Fintype R]

/-- The same stocks work under constant equivalent limits. Transfers can differ. -/
theorem stocks_iff (hk : ∀ s r, 0 ≤ k s r) (b : R → ℝ) :
    (∀ s, canFund b (k s) (d s)) ↔ ∀ s, canFund b (credit d k) (d s) := by
  simp only [canFund_iff _ _ _ (hk _), canFund_iff _ _ _ (credit_nonneg d k hk)]
  constructor
  · intro h s
    refine ⟨(h s).1, fun r => ?_⟩
    obtain ⟨t, ht⟩ := peak_eq (d - k) r
    simp only [credit, ht, Pi.add_apply, Pi.sub_apply]
    have hi : d t r ≤ b r + k t r := (h t).2 r
    linarith [le_peak d s r]
  · intro h s
    refine ⟨(h s).1, fun r => ?_⟩
    obtain ⟨t, ht⟩ := peak_eq d r
    have hi : d t r ≤ b r + credit d k r := (h t).2 r
    have hl : d s r - k s r ≤ peak (d - k) r := le_peak (d - k) s r
    rw [credit, ht] at hi
    simp only [Pi.add_apply]
    linarith

/-- Exact budget threshold, attained by one stock vector across all shocks. -/
theorem budget_iff [Nonempty R] (hk : ∀ s r, 0 ≤ k s r) (B : ℝ) :
    cost d (credit d k) ≤ B ↔ ∃ b : R → ℝ, (∀ r, 0 ≤ b r) ∧
      (∑ r, b r) ≤ B ∧ ∀ s, canFund b (k s) (d s) := by
  rw [cost_le_iff d _ (credit_nonneg d k hk)]
  simp only [stocks_iff d k hk]

/-- The local floor uses the peak of the difference, allowing outages. -/
theorem formula :
    cost d (credit d k) = max (pooled d) (∑ r, max 0 (peak (d - k) r)) := by
  simp [cost, credit]

omit [Fintype R] in
/-- A line unavailable at a peak contributes no capital saving in that region. -/
theorem outage (hk : ∀ s r, 0 ≤ k s r) (s : S) (r : R)
    (h : peak d r = d s r) (ho : k s r = 0) : credit d k r = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) (credit_nonneg d k hk r)
  simpa only [Pi.sub_apply, ho, sub_zero, ← h] using le_peak (d - k) s r

/-- Two lines with identical marginal availability can have opposite values.
Each region can import one unit in exactly one of the two states. -/
theorem timing :
    let x := fun s r : Bool => if s = r then (1 : ℝ) else 0
    let y := fun s r : Bool => x (!s) r
    cost x (credit x x) = 1 ∧ cost x (credit x y) = 2 := by
  intro x y
  have hx (r) : peak x r = 1 := by
    obtain ⟨s, h⟩ := peak_eq x r
    refine le_antisymm ?_ (by simpa [x] using le_peak x r r)
    rw [h]
    unfold x
    split <;> norm_num
  have hy (r) : credit x y r = 0 := by
    apply outage x y _ r r (by simp [hx, x]) (by cases r <;> simp [y, x])
    intros
    unfold y x
    split <;> norm_num
  have hp : pooled x = 1 := by
    have h (s) : ∑ r, x s r = 1 := by simp [x]
    exact le_antisymm (Finset.sup'_le _ _ fun s _ => (h s).le)
      ((h true).ge.trans (Finset.le_sup' (fun s => ∑ r, x s r) (Finset.mem_univ true)))
  have hz (r : Bool) : peak (x - x) r = 0 := by
    obtain ⟨s, h⟩ := peak_eq (x - x) r
    simpa using h
  rw [formula]
  simp only [cost, hp, Fintype.sum_bool, hy, hx, hz]
  norm_num

end MathEconLib.Examples.Choice.StressTransfers
