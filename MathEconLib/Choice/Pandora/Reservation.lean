/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Choice.Pandora
public import MathEconLib.Probability.FinDist.ShortfallThreshold

/-!
# Reservation values for costly inspection with recall

The fee for each box determines a threshold for its expected excess prize. A positive
fee gives a unique reservation value. A free box uses the greatest prize on the support,
so a large prize in an impossible state cannot change the inspection order.

Each box can be priced from its own distribution. Mutual independence enters when the
rule is compared with adaptive policies, as in Weitzman (1979), *Optimal Search for
the Best Alternative*.
-/

@[expose] public noncomputable section

namespace MathEconLib.Pandora

open Probability

variable {I Ω : Type*} [Fintype Ω] (d : FinDist Ω) (X : Ω → I → ℝ) (c : I → ℝ)

/-- For a nonnegative fee, the least value at which the expected excess prize
does not exceed the fee. This value may be negative. -/
def reservationValue (i : I) : ℝ :=
  d.shortfallThreshold (fun u ↦ X u i) (c i)

/-- The reservation value solves the fee equation even for a free box. -/
theorem expect_excess_reservationValue (i : I) (hc : 0 ≤ c i) :
    d.expect (fun u ↦ excess (X u) (reservationValue d X c) i) = c i :=
  d.expect_excess_threshold (fun u ↦ X u i) (c i) hc

/-- A positive fee pins down the reservation value of that box uniquely. -/
theorem expect_excess_eq_fee_iff (z : I → ℝ) (i : I) (hc : 0 < c i) :
    d.expect (fun u ↦ excess (X u) z i) = c i ↔ reservationValue d X c i = z i :=
  d.expect_excess_eq_iff (fun u ↦ X u i) (c i) (z i) hc

/-- At zero fee the rule takes the least upper bound of the supported prizes. -/
theorem reservationValue_le_iff_of_free (i : I) (hc : c i = 0) (k : ℝ) :
    reservationValue d X c i ≤ k ↔ ∀ u, 0 < d.pmf u → X u i ≤ k := by
  rw [reservationValue, hc]
  exact d.shortfallThreshold_zero_le_iff (fun u ↦ X u i) k

/-- A proposed reservation solves the zero-fee equation exactly when it bounds
the prize at every state of positive probability. -/
theorem free_box_iff (z : I → ℝ) (i : I) :
    d.expect (fun u ↦ excess (X u) z i) = 0 ↔ ∀ u, 0 < d.pmf u → X u i ≤ z i := by
  have hn := d.expect_nonneg (fun u ↦ excess (X u) z i) (fun _ ↦ le_max_right _ _)
  rw [le_antisymm_iff, and_iff_left hn]
  exact (d.expect_excess_le_iff (fun u ↦ X u i) 0 (z i) le_rfl).trans
    (d.shortfallThreshold_zero_le_iff (fun u ↦ X u i) (z i))

variable [DecidableEq I]

/-- With independent prizes and nonnegative fees, the rule based on the computed
reservation values earns the expected maximum covered prize. -/
theorem expected_eq_reservationValue (s : Finset I) (a : ℝ)
    (hi : Independent d X) (hc : ∀ i, 0 ≤ c i) :
    d.expect (fun u ↦ payoff (rule (reservationValue d X c)) s a c (X u)) =
      d.expect (fun u ↦ covered s a (X u) (reservationValue d X c)) :=
  expected_eq s a d X c _ hi fun i ↦ expect_excess_reservationValue d X c i (hc i)

/-- No adaptive policy earns more than the rule with these reservation values. -/
theorem optimal_reservationValue (p : Policy I) (s : Finset I) (a : ℝ)
    (hi : Independent d X) (hc : ∀ i, 0 ≤ c i) :
    d.expect (fun u ↦ payoff p s a c (X u)) ≤
      d.expect (fun u ↦ payoff (rule (reservationValue d X c)) s a c (X u)) :=
  optimal p s a d X c _ hi fun i ↦ expect_excess_reservationValue d X c i (hc i)

end MathEconLib.Pandora
