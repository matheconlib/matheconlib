/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import MathEconLib.Probability.FinDist.CauchySchwarz
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Finite changes in stationary rewards

A change of transition probabilities has a signed density against baseline stationary
flows when the new stationary mass times the row change vanishes on null baseline edges.
Pairing this density with the baseline Poisson innovation gives the exact payoff change.
The second moments bound the squared gain, so a proposed recurring fee can be screened
without a mixing rate or a Poisson solution for the new chain.

For a sharp two-state example with unit reward in state one, the probabilities of moving
to state one from states zero and one are (1/10, 3/10) before and (1/5, 2/5) after.
The stationary shares are 1/8 and 1/4. With potential (0, 5/4), the two factors are
2/21 and 21/128, giving exactly (1/8)².

The density is a finite difference, not a derivative. A new edge from a visited state
can violate the density hypothesis. No irreducibility or uniqueness is assumed.
-/

public section

namespace MathEconLib.Probability.FinDist

variable {S : Type*} [Fintype S]

variable {μ ν : FinDist S} {P Q : S → FinDist S} {r u : S → ℝ} {z : S → S → ℝ}

/-- Exact finite response for a common reward and a baseline Poisson potential.
The score uses the new occupancy on the row difference, not on the baseline flow. -/
theorem stationaryResponse_eq
    (hν : finMixture ν Q = ν)
    (hu : ∀ s, r s - μ.expect r = u s - (P s).expect u)
    (hz : ∀ s t, μ.pmf s * (P s).pmf t * z s t =
      ν.pmf s * ((Q s).pmf t - (P s).pmf t)) :
    ν.expect r - μ.expect r =
      μ.expect fun s ↦ (P s).expect fun t ↦ z s t * (u t - (P s).expect u) := by
  have stat := expect_finMixture ν Q u
  rw [hν] at stat
  have row (s : S) : μ.pmf s * (P s).expect (fun t ↦ z s t * (u t - (P s).expect u)) =
      ν.pmf s * ((Q s).expect u - (P s).expect u) := by
    let v := fun t ↦ u t - (P s).expect u
    have hv : (Q s).expect u - (P s).expect u = (Q s).expect v - (P s).expect v := by
      simp only [v, expect_sub, expect_const, sub_self, sub_zero]
    rw [hv]
    simp only [expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change μ.pmf s * ((P s).pmf t * (z s t * v t)) =
      ν.pmf s * ((Q s).pmf t * v t - (P s).pmf t * v t)
    rw [← sub_mul, ← mul_assoc, ← mul_assoc, hz, mul_assoc]
  calc
    _ = ν.expect (fun s ↦ r s - μ.expect r) := by rw [expect_sub, expect_const]
    _ = ν.expect (fun s ↦ (Q s).expect u - (P s).expect u) := by
      simp only [hu, expect_sub, stat]
    _ = _ := by
      rw [expect_eq_sum, expect_eq_sum μ]
      exact Finset.sum_congr rfl fun s _ ↦ (row s).symm

/-- Fluctuation bound for a finite policy change, using baseline second moments. -/
theorem stationaryResponse_sq_le
    (hν : finMixture ν Q = ν)
    (hu : ∀ s, r s - μ.expect r = u s - (P s).expect u)
    (hz : ∀ s t, μ.pmf s * (P s).pmf t * z s t =
      ν.pmf s * ((Q s).pmf t - (P s).pmf t)) :
    (ν.expect r - μ.expect r) ^ 2 ≤
      (μ.expect fun s ↦ (P s).expect fun t ↦ z s t ^ 2) *
      (μ.expect fun s ↦ (P s).expect fun t ↦ (u t - (P s).expect u) ^ 2) := by
  rw [stationaryResponse_eq hν hu hz]
  apply expect_sq_le_expect_mul_expect
  · exact fun s ↦ expect_nonneg _ _ fun _ ↦ sq_nonneg _
  · exact fun s ↦ expect_nonneg _ _ fun _ ↦ sq_nonneg _
  intro s
  exact (P s).expect_mul_sq_le (z s) (fun t ↦ u t - (P s).expect u)

/-- A nonnegative recurring fee at least as large as the response bound rules out
a strict net improvement. The fee and reward use the same per-period units. -/
theorem stationaryReward_sub_fee_le
    (hν : finMixture ν Q = ν)
    (hu : ∀ s, r s - μ.expect r = u s - (P s).expect u)
    (hz : ∀ s t, μ.pmf s * (P s).pmf t * z s t =
      ν.pmf s * ((Q s).pmf t - (P s).pmf t))
    {fee : ℝ} (hf : 0 ≤ fee)
    (hcost : (μ.expect fun s ↦ (P s).expect fun t ↦ z s t ^ 2) *
      (μ.expect fun s ↦ (P s).expect fun t ↦ (u t - (P s).expect u) ^ 2) ≤ fee ^ 2) :
    ν.expect r - fee ≤ μ.expect r := by
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  exact le_of_sq_le_sq ((stationaryResponse_sq_le hν hu hz).trans hcost) hf

end MathEconLib.Probability.FinDist
