/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional finite constant-cost exclusion

A sufficient rejection certificate for a finite set of feasible deviations, with no
exogenous cost bound. Rationalizing constant costs must make revenue gains no larger than
the associated constant-cost quantity changes. Nonnegative aggregation yields a finite
exclusion certificate. Two-sided quantity dominance on every owned product can derive a
cost bound from the same deviation data, which then enters the exclusion inequality.

The application is automobile supply in Berry, Levinsohn, and Pakes (1995).
The finite diagnostic below is an additional calculation. Its inputs are feasible
deviations and their revenue and quantity changes. The companion linked from
`docs/automobile-blp/README.md` checks the inequalities for fixed demand inputs.

## References

Steven Berry, James Levinsohn, and Ariel Pakes (1995), *Automobile Prices in Market
Equilibrium*, Econometrica 63(4), 841–890.
[DOI: 10.2307/2171802](https://doi.org/10.2307/2171802).
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitCostExclusion

open scoped BigOperators

variable {Deviation Product : Type*}

/-- Necessary profit inequalities on the selected feasible deviations.
`r` is total firm revenue change; `s` is quantity change on each owned product. -/
def Rationalizes (D : Finset Deviation) (J : Finset Product)
    (r : Deviation → ℝ) (s : Deviation → Product → ℝ) (c : Product → ℝ) : Prop :=
  ∀ d ∈ D, r d ≤ ∑ j ∈ J, c j * s d j

/-- Nonnegative aggregation preserves the profit inequalities. -/
theorem weighted_revenue_le (D : Finset Deviation) (J : Finset Product)
    (r : Deviation → ℝ) (s : Deviation → Product → ℝ)
    (w : Deviation → ℝ) (c : Product → ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d) (hc : Rationalizes D J r s c) :
    (∑ d ∈ D, w d * r d) ≤ ∑ j ∈ J, c j * (∑ d ∈ D, w d * s d j) := by
  calc
    (∑ d ∈ D, w d * r d) ≤ ∑ d ∈ D, w d * (∑ j ∈ J, c j * s d j) := by
      exact Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hc d hd) (hw d hd))
    _ = ∑ j ∈ J, c j * (∑ d ∈ D, w d * s d j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      ring

/-- Bounded costs explain at most `B` times the L1 quantity imbalance. -/
theorem weighted_revenue_le_cost_bound
    (D : Finset Deviation) (J : Finset Product)
    (r : Deviation → ℝ) (s : Deviation → Product → ℝ)
    (w : Deviation → ℝ) (c : Product → ℝ) (B : ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d) (hc : Rationalizes D J r s c)
    (hB : ∀ j ∈ J, |c j| ≤ B) :
    (∑ d ∈ D, w d * r d) ≤ B * ∑ j ∈ J, |∑ d ∈ D, w d * s d j| := by
  calc
    (∑ d ∈ D, w d * r d) ≤ ∑ j ∈ J, c j * (∑ d ∈ D, w d * s d j) :=
      weighted_revenue_le D J r s w c hw hc
    _ ≤ ∑ j ∈ J, B * |∑ d ∈ D, w d * s d j| := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        c j * (∑ d ∈ D, w d * s d j) ≤ |c j * (∑ d ∈ D, w d * s d j)| := le_abs_self _
        _ = |c j| * |∑ d ∈ D, w d * s d j| := abs_mul _ _
        _ ≤ B * |∑ d ∈ D, w d * s d j| :=
          mul_le_mul_of_nonneg_right (hB j hj) (abs_nonneg _)
    _ = B * ∑ j ∈ J, |∑ d ∈ D, w d * s d j| := (Finset.mul_sum ..).symm

/-- Robust rejection allowing imperfect weighted quantity balance. -/
theorem no_bounded_constant_costs_of_gain
    (D : Finset Deviation) (J : Finset Product)
    (r : Deviation → ℝ) (s : Deviation → Product → ℝ) (w : Deviation → ℝ) (B : ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d)
    (hgain : B * (∑ j ∈ J, |∑ d ∈ D, w d * s d j|) < ∑ d ∈ D, w d * r d) :
    ¬ ∃ c : Product → ℝ, Rationalizes D J r s c ∧ (∀ j ∈ J, |c j| ≤ B) := by
  rintro ⟨c, hc, hB⟩
  exact (not_lt_of_ge (weighted_revenue_le_cost_bound D J r s w c B hw hc hB)) hgain

/-- A deviation that reduces the maximal-cost coordinate with sufficient
quantity dominance yields a data-derived bound on the common cost magnitude.
The algebraic inequality itself needs no strict dominance or positivity premise. -/
theorem cost_bound_from_signed_deviation [DecidableEq Product]
    (J : Finset Product) (j : Product) (hj : j ∈ J)
    (r C : ℝ) (s c : Product → ℝ)
    (hr : r ≤ ∑ k ∈ J, c k * s k)
    (hsign : c j * s j = -C * |s j|)
    (hC : ∀ k ∈ J.erase j, |c k| ≤ C) :
    C * (|s j| - ∑ k ∈ J.erase j, |s k|) ≤ -r := by
  have hrest : (∑ k ∈ J.erase j, c k * s k) ≤ C * ∑ k ∈ J.erase j, |s k| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    calc
      c k * s k ≤ |c k * s k| := le_abs_self _
      _ = |c k| * |s k| := abs_mul _ _
      _ ≤ C * |s k| := mul_le_mul_of_nonneg_right (hC k hk) (abs_nonneg _)
  rw [← J.sum_erase_add (fun k => c k * s k) hj, hsign] at hr
  nlinarith

/-- A sufficient rejection certificate for a finite set of feasible deviations, with no
exogenous cost bound.
For every owned product, feasible moves in both quantity directions strictly
dominate changes in the other owned products. Revenue bounds on these moves
force every rationalizing constant cost into `[-B,B]`. The weighted certificate
then excludes those costs. All changes and bounds are supplied as premises. -/
theorem no_constant_costs_of_two_sided_dominance [DecidableEq Product]
    (D : Finset Deviation) (J : Finset Product) (hJ : J.Nonempty)
    (r : Deviation → ℝ) (s : Deviation → Product → ℝ)
    (w : Deviation → ℝ) (B : ℝ)
    (hneg : ∀ j ∈ J, ∃ d ∈ D, s d j < 0 ∧
      (∑ k ∈ J.erase j, |s d k|) < |s d j| ∧
      |r d| ≤ B * (|s d j| - ∑ k ∈ J.erase j, |s d k|))
    (hpos : ∀ j ∈ J, ∃ d ∈ D, 0 < s d j ∧
      (∑ k ∈ J.erase j, |s d k|) < |s d j| ∧
      |r d| ≤ B * (|s d j| - ∑ k ∈ J.erase j, |s d k|))
    (hw : ∀ d ∈ D, 0 ≤ w d)
    (hgain : B * (∑ j ∈ J, |∑ d ∈ D, w d * s d j|) < ∑ d ∈ D, w d * r d) :
    ¬ ∃ c : Product → ℝ, Rationalizes D J r s c := by
  rintro ⟨c, hc⟩
  obtain ⟨j, hj, hmax⟩ := J.exists_max_image (fun k => |c k|) hJ
  have hselected : ∃ d ∈ D, c j * s d j = -|c j| * |s d j| ∧
      (∑ k ∈ J.erase j, |s d k|) < |s d j| ∧
      |r d| ≤ B * (|s d j| - ∑ k ∈ J.erase j, |s d k|) := by
    by_cases hsign : 0 ≤ c j
    · obtain ⟨d, hd, hs, hdom, hr⟩ := hneg j hj
      refine ⟨d, hd, ?_, hdom, hr⟩
      rw [abs_of_nonneg hsign, abs_of_neg hs]
      ring
    · obtain ⟨d, hd, hs, hdom, hr⟩ := hpos j hj
      refine ⟨d, hd, ?_, hdom, hr⟩
      rw [abs_of_neg (lt_of_not_ge hsign), abs_of_pos hs]
      ring
  obtain ⟨d, hd, hsign, hdom, hr⟩ := hselected
  have hcost := cost_bound_from_signed_deviation J j hj (r d) |c j| (s d) c
    (hc d hd) hsign (fun k hk => hmax k (Finset.mem_of_mem_erase hk))
  have hbound : |c j| ≤ B := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hdom)).mp
    exact hcost.trans ((neg_le_abs (r d)).trans hr)
  have hall : ∀ k ∈ J, |c k| ≤ B := fun k hk => (hmax k hk).trans hbound
  exact no_bounded_constant_costs_of_gain D J r s w B hw hgain ⟨c, hc, hall⟩

end MathEconLib.Examples.Econometrics.MixedLogitCostExclusion
