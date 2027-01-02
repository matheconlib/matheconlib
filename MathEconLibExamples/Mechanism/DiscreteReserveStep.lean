/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLibExamples.Mechanism.SecondPricePivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A finite two-bidder reserve step

For two iid value draws, raising a second-price reserve across a gap in the
finite value grid has a tie correction absent in one-buyer posted pricing.
The auction sells whenever at least one bid reaches the reserve, and the
winner pays the larger of the reserve and the losing bid. At tied bids it
sells to one bidder; seller revenue is independent of which one.

This is a revenue comparison within the specified reserve family, not an
optimality theorem over arbitrary discrete incentive-compatible mechanisms.
The reserve-free endpoint agrees with Arthur Freitas Ramos's native
SecondPricePivot example. The discrete comparison is motivated by Vickrey
and Myerson's auction theory; no novelty claim.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.ReserveStep

open MathEconLib.Probability
open scoped NNReal

/-- Indicator of falling strictly below a reserve. Equality is eligible. -/
noncomputable def low (r x : ℝ) : ℝ := if x < r then 1 else 0

/-- Realized two-bidder second-price revenue with reserve. -/
noncomputable def profileRevenue (r x y : ℝ) : ℝ :=
  if x < r ∧ y < r then 0 else max r (min x y)

variable {α : Type*} [Fintype α]

/-- CDF with strict cutoff. -/
noncomputable def below (d : FinDist α) (v : α → ℝ) (r : ℝ) : ℝ :=
  d.expect (fun a ↦ low r (v a))

/-- Two independent draws from the same finite law. -/
noncomputable def expectedRevenue (d : FinDist α) (v : α → ℝ) (r : ℝ) : ℝ :=
  d.expect (fun a ↦ d.expect (fun b ↦ profileRevenue r (v a) (v b)))

/-- Single-buyer posted revenue under the same eligibility rule. -/
noncomputable def postedRevenue (d : FinDist α) (v : α → ℝ) (r : ℝ) : ℝ :=
  d.expect (fun a ↦ if v a < r then 0 else r)

private theorem expect_affine (d : FinDist α) (f g : α → ℝ) (a b c : ℝ) :
    d.expect (fun x ↦ a * f x + b * g x + c) =
      a * d.expect f + b * d.expect g + c := by
  simp only [FinDist.expect, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm (d.pmf _) a, mul_left_comm (d.pmf _) b]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, d.sum_one, one_mul]

/-- The pointwise reserve increase separates the newly more expensive sales
from the trades lost at the previous threshold. No atom may lie strictly
between the two thresholds. -/
theorem profile_step {r s x y : ℝ} (hrs : r < s)
    (hxg : x < s → x ≤ r) (hyg : y < s → y ≤ r) :
    profileRevenue s x y - profileRevenue r x y =
      (s - r) * (1 - 2 * low s x) * low s y - r * low s x * low s y +
        r * low r x * low r y + (s - r) * low s x := by
  by_cases hx : x < s
  · by_cases hy : y < s
    · have hmin : min x y ≤ r := (min_le_left x y).trans (hxg hx)
      by_cases hxr : x < r <;> by_cases hyr : y < r <;>
        simp [profileRevenue, low, hx, hy, hxr, hyr, max_eq_left hmin] <;> ring
    · have hys : s ≤ y := le_of_not_gt hy
      have hyr : ¬ y < r := not_lt_of_ge (hrs.le.trans hys)
      have hm : min x y = x := min_eq_left (hx.le.trans hys)
      simp [profileRevenue, low, hx, hy, hyr, hm, max_eq_left (hxg hx),
        max_eq_left hx.le]
  · have hxs : s ≤ x := le_of_not_gt hx
    have hxr : ¬ x < r := not_lt_of_ge (hrs.le.trans hxs)
    by_cases hy : y < s
    · have hm : min x y = y := min_eq_right (hy.le.trans hxs)
      simp [profileRevenue, low, hx, hy, hxr, hm, max_eq_left (hyg hy),
        max_eq_left hy.le]
    · have hys : s ≤ y := le_of_not_gt hy
      have hyr : ¬ y < r := not_lt_of_ge (hrs.le.trans hys)
      have hm : s ≤ min x y := le_min hxs hys
      simp [profileRevenue, low, hx, hy, hxr, hyr, max_eq_right hm,
        max_eq_right (hrs.le.trans hm)]

/-- The exact revenue increment in terms of the two CDF values. -/
theorem expected_step (d : FinDist α) (v : α → ℝ) {r s : ℝ}
    (hrs : r < s) (hgap : ∀ a, v a < s → v a ≤ r) :
    expectedRevenue d v s - expectedRevenue d v r =
      2 * (s - r) * below d v s * (1 - below d v s) -
        r * (below d v s ^ 2 - below d v r ^ 2) := by
  unfold expectedRevenue
  rw [← d.expect_sub]
  have hinner (a : α) :
      d.expect (fun b ↦ profileRevenue s (v a) (v b)) -
        d.expect (fun b ↦ profileRevenue r (v a) (v b)) =
      ((s - r) * (1 - 2 * low s (v a)) - r * low s (v a)) * below d v s +
        r * low r (v a) * below d v r + (s - r) * low s (v a) := by
    rw [← d.expect_sub]
    calc
      _ = d.expect (fun b ↦
          ((s - r) * (1 - 2 * low s (v a)) - r * low s (v a)) * low s (v b) +
          r * low r (v a) * low r (v b) + (s - r) * low s (v a)) := by
        apply congrArg (d.expect : (α → ℝ) → ℝ)
        funext b
        rw [profile_step hrs (hgap a) (hgap b)]
        ring
      _ = _ := expect_affine d _ _ _ _ _
  calc
    _ = d.expect (fun a ↦
        ((s - r) * (1 - 2 * below d v s) - r * below d v s) * low s (v a) +
          r * below d v r * low r (v a) + (s - r) * below d v s) := by
      apply congrArg (d.expect : (α → ℝ) → ℝ)
      funext a
      rw [hinner]
      ring
    _ = _ := by
      rw [expect_affine]
      simp only [below]
      ring

/-- The one-buyer revenue is reserve times sale probability. -/
theorem posted_eq (d : FinDist α) (v : α → ℝ) (r : ℝ) :
    postedRevenue d v r = r * (1 - below d v r) := by
  unfold postedRevenue
  calc
    _ = d.expect (fun a ↦ -r * low r (v a) + 0 * low r (v a) + r) := by
      apply congrArg (d.expect : (α → ℝ) → ℝ)
      funext a
      by_cases h : v a < r <;> simp [low, h]
    _ = _ := by
      rw [expect_affine]
      change -r * below d v r + 0 * below d v r + r = _
      ring

/-- Raising a reserve across a support gap produces a tie correction, nonnegative when `0 ≤ r`,
relative to the corresponding one-buyer revenue difference. -/
theorem tie_correction (d : FinDist α) (v : α → ℝ) {r s : ℝ}
    (hrs : r < s) (hgap : ∀ a, v a < s → v a ≤ r) :
    expectedRevenue d v s - expectedRevenue d v r =
      2 * below d v s * (postedRevenue d v s - postedRevenue d v r) +
        r * (below d v s - below d v r) ^ 2 := by
  rw [expected_step d v hrs hgap, posted_eq, posted_eq]
  ring

/-- The zero-reserve rule is the revenue of the existing native Vickrey
auction on its nonnegative bid domain, including ties. -/
theorem zero_native (b : Fin 2 → ℝ≥0) :
    profileRevenue 0 (b 0 : ℝ) (b 1 : ℝ) = SecondPricePivot.auction.revenue b := by
  have h0 : ¬ (b 0 : ℝ) < 0 := not_lt_of_ge (b 0).property
  simp only [profileRevenue, h0, false_and, ite_false,
    MathEconLib.Mechanism.revenue_eq_sum_payment, Fin.sum_univ_two,
    SecondPricePivot.payment]
  by_cases h : b 1 ≤ b 0
  · simp [SecondPricePivot.winner, SecondPricePivot.other, h]
  · have h' : (b 0 : ℝ) ≤ (b 1 : ℝ) := (le_of_not_ge h : b 0 ≤ b 1)
    simp [SecondPricePivot.winner, SecondPricePivot.other, h, min_eq_left h']

/-- A two-value iid distribution with three fifths on the lower value. -/
noncomputable def binaryLaw : FinDist (Fin 2) :=
  ⟨fun i ↦ if i = 0 then 3 / 5 else 2 / 5, by
    intro i
    by_cases h : i = 0 <;> norm_num [h], by norm_num [Fin.sum_univ_two]⟩

/-- Values one and two. -/
def binaryValue (i : Fin 2) : ℝ := if i = 0 then 1 else 2

/-- The single-buyer optimum on these two support thresholds is the lower
one, but the two-bidder reserve comparison strictly reverses. Tied profiles
contribute to this difference. -/
theorem monopoly_reserve_reversal :
    postedRevenue binaryLaw binaryValue 1 = 1 ∧
    postedRevenue binaryLaw binaryValue 2 = 4 / 5 ∧
    expectedRevenue binaryLaw binaryValue 1 = 29 / 25 ∧
    expectedRevenue binaryLaw binaryValue 2 = 32 / 25 := by
  have h0 : binaryLaw (0 : Fin 2) = 3 / 5 := by
    change (if (0 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5) = 3 / 5
    norm_num
  have h1 : binaryLaw (1 : Fin 2) = 2 / 5 := by
    change (if (1 : Fin 2) = 0 then (3 / 5 : ℝ) else 2 / 5) = 2 / 5
    norm_num
  norm_num [postedRevenue, expectedRevenue, binaryValue, h0, h1,
    FinDist.expect, smul_eq_mul, Fin.sum_univ_two, profileRevenue]

end MathEconLib.Examples.Mechanism.ReserveStep
end
