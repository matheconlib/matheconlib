/-
Copyright (c) 2026 Asem Abdelfattah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asem Abdelfattah
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Niskanen's budget-maximizing bureau

A bureau supplies one good and wants the largest budget it can get. This module compares the total
surplus it leaves with the total surplus left by a monopoly that charges one price per unit, when
both face the same linear demand and the same linear factor supply price.

## The offer

The bureau makes an all-or-nothing offer: a whole output `q` in exchange for a whole budget `B`. The
total value `V q` is the most that consumers would pay for `q` rather than reject the offer. They
accept when `B ≤ V q`, so they also accept when they are indifferent. The budget must cover the
bureau's outlay `C q`, so an offer needs `C q ≤ B ≤ V q`. Such a budget exists when `C q ≤ V q`, and
the largest is `V q`. Niskanen says that a bureau can take all of the consumer surplus (p. 294);
acceptance at indifference is how this module makes that precise.

`budgetMaximizers V C` is the set of outputs with the largest `V q` among those with `0 ≤ q` and
`C q ≤ V q`. It allows any real-valued `V` and `C`, so budgets can be negative in general. In the
linear model `V 0 = C 0 = 0`. Zero output for a zero budget is then a feasible offer, so the largest
budget is never negative.

## Two costs

In the linear model, inverse demand is `a - b * q` and the factor supply price is `c + d * q`, where
`d` is the signed slope of the factor price. Both are used without truncation at zero. Every factor
is paid the same price, `c + d * q`, so outlay exceeds resource cost by `d * q ^ 2 / 2`. At positive
output this gap is a positive rent to factor owners when `0 < d`, zero when `d = 0`, and negative
when `d < 0`.

* `outlay` includes the gap. It decides which outputs the bureau can afford, and it is the cost in
  the monopoly's profit.
* `resourceCost` leaves the gap out, because it is a transfer between the producer and factor
  owners. It is the cost in the surplus of both producers.

## Main statements

* `mem_monopolyOutputs_iff`: the monopoly's output is `(a - c) / (2 * (b + d))`.
* `mem_budgetMaximizers_linear_iff`: when the budget constraint binds, the bureau's output is
  `2 * (a - c) / (b + 2 * d)`.
* `bureau_surplus_lt_monopoly_iff`: when the budget constraint binds, the bureau leaves less surplus
  than the monopoly if and only if `2 * d < b`, where `d` is the signed slope of the factor price.
* `bureau_surplus_eq_monopoly_iff`: the two surpluses are equal if and only if `2 * d = b`.

The assumption `hbind : a * (b - 2 * d) ≤ 2 * b * c` says that the largest affordable output,
`2 * (a - c) / (b + 2 * d)`, is at or below `a / b`, where marginal value reaches zero. When
`2 * d < b`, this is the cutoff printed on p. 295, `a < 2 * b * c / (b - 2 * d)`, with equality
included. At equality the article's two output formulas, `2 * (a - c) / (b + 2 * d)` and `a / b`,
coincide, and the budget still equals the outlay.

## Relation to the source

The article states the linear model and the bureau's output on pp. 294–295. On p. 298 it says that
substituting a bureau for a monopoly reduces aggregate surplus, and gives no condition on the
slopes. The results here show that the claim needs one: it holds in the binding case exactly when
`2 * d < b`. `MathEconLibExamples.PublicChoice.Niskanen` has a counterexample at parameters on the
axis of the article's Figure 5 (p. 302).

This module does not cover the case where the bureau's budget exceeds its outlay, nor bureaus and
monopolies that pay each factor only its supply price. See #1489.

## References

William A. Niskanen (1968), *The Peculiar Economics of Bureaucracy*, *American Economic Review*
**58**(2), 293–305. <https://www.jstor.org/stable/1831817>

Adapted from the author's Lean development
[niskanen-lean](https://github.com/AsemAbdelfattah/niskanen-lean) (Apache-2.0),
[DOI: 10.5281/zenodo.25098818](https://doi.org/10.5281/zenodo.25098818). A paper on that
development is in preparation.
-/

@[expose] public noncomputable section

namespace MathEconLib.PublicChoice.Niskanen

open Preferences

/-- The outputs that bring a bureau the largest budget, given total value `V` and outlay `C`.

The bureau makes an all-or-nothing offer and consumers accept at indifference, so the largest budget
for output `q` is `V q`, the most they would pay rather than reject the offer. An output is feasible
when it is nonnegative and this budget covers its outlay. -/
def budgetMaximizers (V C : ℝ → ℝ) : Set ℝ :=
  Choice.maximizers (Preference.ofUtility V) {q | 0 ≤ q ∧ C q ≤ V q}

/-- Total value to consumers of output `q` under inverse demand `a - b * q`. -/
def totalValue (a b q : ℝ) : ℝ := a * q - b * q ^ 2 / 2

/-- Spending on output `q` when every factor is paid the supply price `c + d * q`. The slope `d` is
signed. -/
def outlay (c d q : ℝ) : ℝ := c * q + d * q ^ 2

/-- Resource cost of output `q`: the area under the factor supply price `c + d * q`. It is `outlay`
less `d * q ^ 2 / 2`. At positive output that gap is a positive rent to factor owners when `0 < d`,
zero when `d = 0`, and negative when `d < 0`. -/
def resourceCost (c d q : ℝ) : ℝ := c * q + d * q ^ 2 / 2

/-- Total surplus from output `q`: total value less resource cost. -/
def surplus (a b c d q : ℝ) : ℝ := totalValue a b q - resourceCost c d q

/-- The nonnegative outputs that give the largest profit to a monopoly charging one price per unit.
Its cost is `outlay`. -/
def monopolyOutputs (a b c d : ℝ) : Set ℝ :=
  Choice.maximizers (Preference.ofUtility fun q ↦ (a - b * q) * q - outlay c d q) (Set.Ici 0)

variable {a b c d q qm qn : ℝ}

/-- The monopoly has exactly one optimal output, `(a - c) / (2 * (b + d))`. -/
theorem mem_monopolyOutputs_iff (hbd : 0 < b + d) (hca : c < a) :
    q ∈ monopolyOutputs a b c d ↔ q = (a - c) / (2 * (b + d)) := by
  set m := (a - c) / (2 * (b + d)) with hm
  have hm' : 2 * (b + d) * m = a - c := by rw [hm]; field_simp
  have hm0 : 0 ≤ m := div_nonneg (by linarith) (by linarith)
  have gap (x : ℝ) : ((a - b * m) * m - outlay c d m) - ((a - b * x) * x - outlay c d x) =
      (b + d) * (x - m) ^ 2 := by
    unfold outlay; linear_combination (x - m) * hm'
  refine (Choice.mem_maximizers_ofUtility _).trans ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · have h1 : (a - b * m) * m - outlay c d m ≤ (a - b * q) * q - outlay c d q := h hm0
    have h2 : (b + d) * (q - m) ^ 2 ≤ 0 := by linarith [gap q]
    have h3 : (q - m) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h2 hbd) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
  · rintro rfl
    refine ⟨hm0, fun x _ ↦ ?_⟩
    change (a - b * x) * x - outlay c d x ≤ (a - b * m) * m - outlay c d m
    linarith [gap x, mul_nonneg hbd.le (sq_nonneg (x - m))]

/-- When the budget constraint binds (`hbind`), the bureau has exactly one optimal output,
`2 * (a - c) / (b + 2 * d)`. There the budget equals the outlay. -/
theorem mem_budgetMaximizers_linear_iff (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) :
    q ∈ budgetMaximizers (totalValue a b) (outlay c d) ↔ q = 2 * (a - c) / (b + 2 * d) := by
  set m := 2 * (a - c) / (b + 2 * d) with hm
  have hm' : (b + 2 * d) * m = 2 * (a - c) := by rw [hm]; field_simp
  have hm0 : 0 < m := div_pos (by linarith) hb2d
  -- Marginal value is still nonnegative at `m`.
  have hbm : b * m ≤ a := by
    refine le_of_mul_le_mul_right ?_ hb2d
    linarith [show b * m * (b + 2 * d) = 2 * b * (a - c) by linear_combination b * hm']
  have slack (x : ℝ) : totalValue a b x - outlay c d x = (b + 2 * d) / 2 * (x * (m - x)) := by
    unfold totalValue outlay; linear_combination -(x / 2) * hm'
  have diff (x : ℝ) : totalValue a b m - totalValue a b x = (m - x) * (a - b * (m + x) / 2) := by
    unfold totalValue; ring
  have feas : outlay c d m ≤ totalValue a b m := by
    have := slack m; simp only [sub_self, mul_zero] at this; linarith
  -- No output above `m` is affordable.
  have le_m {x : ℝ} (hx : 0 ≤ x) (h : outlay c d x ≤ totalValue a b x) : x ≤ m := by
    by_contra! hlt
    have : 0 < (b + 2 * d) / 2 * (x * (x - m)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith [slack x]
  refine (Choice.mem_maximizers_ofUtility _).trans ⟨fun ⟨⟨h0, hf⟩, h⟩ ↦ ?_, ?_⟩
  · have h1 : totalValue a b m ≤ totalValue a b q := h ⟨hm0.le, feas⟩
    refine (le_m h0 hf).antisymm (not_lt.1 fun hlt ↦ ?_)
    have : 0 < (m - q) * (a - b * (m + q) / 2) :=
      mul_pos (by linarith) (by nlinarith [mul_pos hb (sub_pos.2 hlt)])
    linarith [diff q]
  · rintro rfl
    refine ⟨⟨hm0.le, feas⟩, fun x hx ↦ ?_⟩
    change totalValue a b x ≤ totalValue a b m
    have hxm := le_m hx.1 hx.2
    have : 0 ≤ (m - x) * (a - b * (m + x) / 2) :=
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg hb.le (sub_nonneg.2 hxm)])
    linarith [diff x]

/-- The monopoly's surplus less the bureau's is a positive multiple of `b - 2 * d`. -/
private theorem exists_pos_surplus_sub_eq (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) (hm : qm ∈ monopolyOutputs a b c d)
    (hn : qn ∈ budgetMaximizers (totalValue a b) (outlay c d)) :
    ∃ k, 0 < k ∧ surplus a b c d qm - surplus a b c d qn = k * (b - 2 * d) := by
  have hbd : 0 < b + d := by linarith
  have hk : 0 < 3 * b + 2 * d := by linarith
  have hac : 0 < a - c := sub_pos.2 hca
  rw [mem_monopolyOutputs_iff hbd hca] at hm
  rw [mem_budgetMaximizers_linear_iff hb hb2d hca hbind] at hn
  refine ⟨(a - c) ^ 2 * (3 * b + 2 * d) / (8 * (b + d) * (b + 2 * d) ^ 2), by positivity, ?_⟩
  subst hm hn
  unfold surplus totalValue resourceCost
  field_simp
  ring

/-- When the budget constraint binds (`hbind`), a bureau leaves less total surplus than a monopoly
if and only if `2 * d < b`, where `d` is the signed slope of the factor price. -/
theorem bureau_surplus_lt_monopoly_iff (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) (hm : qm ∈ monopolyOutputs a b c d)
    (hn : qn ∈ budgetMaximizers (totalValue a b) (outlay c d)) :
    surplus a b c d qn < surplus a b c d qm ↔ 2 * d < b := by
  obtain ⟨k, hk, h⟩ := exists_pos_surplus_sub_eq hb hb2d hca hbind hm hn
  rw [← sub_pos, h, mul_pos_iff_of_pos_left hk, sub_pos]

/-- When the budget constraint binds (`hbind`), a bureau and a monopoly leave the same total surplus
if and only if `2 * d = b`. -/
theorem bureau_surplus_eq_monopoly_iff (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) (hm : qm ∈ monopolyOutputs a b c d)
    (hn : qn ∈ budgetMaximizers (totalValue a b) (outlay c d)) :
    surplus a b c d qn = surplus a b c d qm ↔ 2 * d = b := by
  obtain ⟨k, hk, h⟩ := exists_pos_surplus_sub_eq hb hb2d hca hbind hm hn
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero, or_iff_right hk.ne', sub_eq_zero, eq_comm]

end MathEconLib.PublicChoice.Niskanen
