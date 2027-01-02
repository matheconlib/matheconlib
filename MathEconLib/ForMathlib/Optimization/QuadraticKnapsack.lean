/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.Order.WeightedShortfall
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous separable quadratic knapsack

Given positive weights `η : ι → ℝ`, caps `c : ι → ℝ` and a target `X`, minimize
`∑ k, η k * (v k) ^ 2` over allocations `v` with `0 ≤ v k ≤ c k` for every `k` and
`∑ k, v k = X`. When feasible, the optimum is the clipped allocation `k ↦ min (c k) (μ / η k)` at a
multiplier `μ ≥ 0` (the water-filling solution).

## Main results

* `exists_isFeasible_iff`: a feasible allocation exists iff every cap is nonnegative and
  `0 ≤ X ≤ ∑ k, c k`.
* `cost_sub_cost_eq`: an exact loss identity. If `v = clipped η c μ`, then any allocation `w`
  with the same total costs
  `∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k)` more than `v`.
  When `w` respects the caps both sums are nonnegative. For nonnegative caps and `μ ≥ 0`,
  a clipped allocation meeting the target is therefore optimal
  (`isOptimal_clipped`), and the identity gives the exact loss of any other allocation
  with the same total.
* `isLeast_multiplier`: the unfilled capacity is a weighted shortfall at the multiplier.
  Testing the weighted caps gives the least nonnegative multiplier that meets the target.
* `isOptimal_iff`: for positive weights and nonnegative caps, an allocation is optimal iff
  it is `clipped η c μ` for some `μ ≥ 0` at which it meets the target.
  `existsUnique_isOptimal` gives a unique allocation when a feasible allocation exists.
  At full capacity several multipliers can give that allocation.
* `isOptimal_zero`, `isOptimal_cap`: for nonnegative caps and positive weights, at `X = 0`
  the zero allocation is the
  only feasible one (multiplier `0`); at full capacity the caps are.
* `IsOptimal.mul_eq_mul_of_lt_cap`, `IsOptimal.mul_le_mul_of_lt_cap`: an optimal allocation
  equalizes `η k * v k`, half the marginal cost `2 * η k * v k`, across coordinates whose cap is
  slack, and capped coordinates have `η k * v k` at most that level. The multiplier `μ` is this
  common level, half the common marginal cost.
* `not_isOptimal_const`: with positive weights, a positive constant allocation cannot be
  optimal if two
  coordinates have slack caps and unequal weights.
* `isOptimal_proportional`: for `V k > 0`, `a > 0`, `ρ ≥ 0` and `0 ≤ X ≤ ρ * ∑ k, V k`,
  weights `a / V k` and caps `ρ * V k` give an optimum proportional to `V`.

The label type `ι` is any finite type, including an empty one. Optimality is stated with Mathlib's
`IsMinOn` over the feasible set.

## Reading as optimal execution

Selling a fixed order of `X` shares over trading periods `k`, risk-neutrally, with known linear
temporary-impact coefficients `η k` and participation caps `c k`, is a capped, period-dependent
adaptation of Almgren and Chriss (2001, §1.5 and §2.1). Their constant-coefficient baseline has a
uniform optimum. With positive weights, a feasible positive uniform schedule costs strictly
more than the optimum if two slack periods have unequal weights. At zero target, nonnegative
caps make zero the unique feasible schedule and hence optimal. For expected volumes `V k > 0`,
`a > 0`, `ρ ≥ 0` and `0 ≤ X ≤ ρ * ∑ k, V k`, setting `η k = a / V k` and `c k = ρ * V k`
gives an optimal schedule proportional to expected volume. The worked example is
`MathEconLibExamples/Optimization/Liquidation.lean`. Risk aversion, permanent or transient
impact, and price dynamics are not covered.

## References

Peter Brucker (1984), *An O(n) algorithm for quadratic knapsack problems*,
*Operations Research Letters* **3**, 163–166.
[DOI: 10.1016/0167-6377(84)90010-5](https://doi.org/10.1016/0167-6377(84)90010-5).

Robert Almgren and Neil Chriss (2001), *Optimal execution of portfolio transactions*,
*Journal of Risk* **3**(2), 5–39.
[DOI: 10.21314/JOR.2001.041](https://doi.org/10.21314/JOR.2001.041).
-/

@[expose] public noncomputable section

namespace QuadraticKnapsack

open Finset MathEconLib

variable {ι : Type*}

/-- At multiplier `μ`, coordinate `k` receives `min (c k) (μ / η k)`.
For `η k ≠ 0`, the unclipped amount `μ / η k` has half-marginal cost `μ`.
At zero weight, the allocation in that coordinate is `min (c k) 0`. -/
def clipped (η c : ι → ℝ) (μ : ℝ) : ι → ℝ := fun k ↦ min (c k) (μ / η k)

theorem clipped_apply (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clipped η c μ k = min (c k) (μ / η k) := rfl

theorem clipped_le_cap (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clipped η c μ k ≤ c k :=
  min_le_left _ _

theorem clipped_nonneg {η c : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hμ : 0 ≤ μ) (k : ι) : 0 ≤ clipped η c μ k :=
  le_min (hc k) (div_nonneg hμ (hη k).le)

/-- With nonnegative caps the clipped allocation at zero is zero. -/
theorem clipped_zero {η c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) : clipped η c 0 = 0 := by
  funext k
  rw [clipped_apply, zero_div, min_eq_right (hc k), Pi.zero_apply]

/-- With positive weights, the clipped allocation equals the caps exactly when the multiplier
is at least every weighted cap. -/
theorem clipped_eq_cap_iff {η c : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k) :
    clipped η c μ = c ↔ ∀ k, η k * c k ≤ μ := by
  rw [funext_iff]
  exact forall_congr' fun k ↦ by
    rw [clipped_apply, min_eq_left_iff, le_div_iff₀ (hη k), mul_comm]

variable [Fintype ι]

/-- The weighted quadratic cost `∑ k, η k * (v k) ^ 2` of the allocation `v`. -/
def cost (η v : ι → ℝ) : ℝ := ∑ k, η k * v k ^ 2

/-- An allocation `v` is feasible for caps `c` and target `X` if it is nonnegative, respects
every cap, and sums to `X`. -/
def IsFeasible (c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ (∀ k, v k ≤ c k) ∧ ∑ k, v k = X

/-- An allocation is optimal if it is feasible and minimizes the cost on the feasible set. -/
def IsOptimal (η c : ι → ℝ) (X : ℝ) (v : ι → ℝ) : Prop :=
  IsFeasible c X v ∧ IsMinOn (cost η) {w | IsFeasible c X w} v

theorem isOptimal_iff_forall {η c v : ι → ℝ} {X : ℝ} :
    IsOptimal η c X v ↔ IsFeasible c X v ∧ ∀ w, IsFeasible c X w → cost η v ≤ cost η w := by
  rw [IsOptimal, isMinOn_iff]
  rfl

/-- An optimal allocation costs no more than any feasible allocation. -/
theorem IsOptimal.cost_le {η c v w : ι → ℝ} {X : ℝ} (hv : IsOptimal η c X v)
    (hw : IsFeasible c X w) : cost η v ≤ cost η w :=
  (isOptimal_iff_forall.mp hv).2 w hw

/-- With positive weights, nonnegative caps and `μ ≥ 0`, hitting the target gives feasibility. -/
theorem isFeasible_clipped {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clipped η c μ k = X) :
    IsFeasible c X (clipped η c μ) :=
  ⟨clipped_nonneg hη hc hμ, clipped_le_cap η c μ, hX⟩

/-- **Exact loss identity.** For any `μ` and allocations `v`, `w` with the same total, the extra
cost of `w` over `v` splits into a quadratic distance term and a multiplier term. This is pure
algebra; the caps enter only when both terms are shown nonnegative. -/
theorem cost_sub_cost_eq (η v w : ι → ℝ) (μ : ℝ)
    (hsum : ∑ k, w k = ∑ k, v k) :
    cost η w - cost η v =
      ∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k) := by
  have hzero : ∑ k, (v k - w k) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : ∑ k, (μ - η k * v k) * (v k - w k) =
      μ * ∑ k, (v k - w k) + ∑ k, η k * v k * (w k - v k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcost : cost η w - cost η v =
      ∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, η k * v k * (w k - v k) := by
    unfold cost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcost, hsplit, hzero, mul_zero, zero_add]

/-- For a positive weight, the multiplier term is nonnegative when `w` respects the cap. -/
theorem multiplier_term_nonneg {η c μ w : ℝ} (hη : 0 < η) (hw : w ≤ c) :
    0 ≤ (μ - η * min c (μ / η)) * (min c (μ / η) - w) := by
  rcases le_total c (μ / η) with h | h
  · rw [min_eq_left h]
    have hηc : η * c ≤ μ := by
      rw [le_div_iff₀ hη] at h
      linarith [mul_comm c η]
    exact mul_nonneg (by linarith) (by linarith)
  · have hcancel : η * (μ / η) = μ := by field_simp
    rw [min_eq_right h, hcancel, sub_self, zero_mul]

/-- For positive weights and equal totals, a cap-respecting allocation's extra cost over the
clipped allocation is at least their weighted squared distance. -/
theorem sum_sq_le_cost_sub {η c w : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k)
    (hw : ∀ k, w k ≤ c k) (hsum : ∑ k, w k = ∑ k, clipped η c μ k) :
    ∑ k, η k * (w k - clipped η c μ k) ^ 2 ≤
      cost η w - cost η (clipped η c μ) := by
  rw [cost_sub_cost_eq η (clipped η c μ) w μ hsum]
  have hterm : 0 ≤ ∑ k, (μ - η k * clipped η c μ k) *
      (clipped η c μ k - w k) :=
    Finset.sum_nonneg fun k _ ↦ multiplier_term_nonneg (hη k) (hw k)
  linarith

/-- With positive weights and nonnegative caps, any `μ ≥ 0` whose clipped allocation sums
to `X` certifies optimality. -/
theorem isOptimal_clipped {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clipped η c μ k = X) :
    IsOptimal η c X (clipped η c μ) := by
  refine isOptimal_iff_forall.mpr ⟨isFeasible_clipped hη hc hμ hX, fun w hw ↦ ?_⟩
  have h := sum_sq_le_cost_sub hη hw.2.1 (hw.2.2.trans hX.symm)
  have hnonneg : 0 ≤ ∑ k, η k * (w k - clipped η c μ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _)
  linarith

/-- With positive weights, any different allocation respecting the caps and having the same
total as the clipped allocation costs strictly more. -/
theorem cost_clipped_lt {η c w : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k)
    (hw : ∀ k, w k ≤ c k) (hsum : ∑ k, w k = ∑ k, clipped η c μ k)
    (hne : w ≠ clipped η c μ) :
    cost η (clipped η c μ) < cost η w := by
  have h := sum_sq_le_cost_sub hη hw hsum
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ k, η k * (w k - clipped η c μ k) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hη j).le (sq_nonneg _))
      ⟨k, Finset.mem_univ k, mul_pos (hη k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  linarith

/-- Unallocated capacity at level `μ` is the shortfall of the weighted caps above `μ`,
with reciprocal weights. This identity also holds at signed levels. -/
theorem loss_eq_sum_sub_sum_clipped {η : ι → ℝ} (hη : ∀ k, 0 < η k) (c : ι → ℝ) (μ : ℝ) :
    WeightedShortfall.loss (fun k ↦ (η k)⁻¹) (fun k ↦ η k * c k) μ =
      (∑ k, c k) - ∑ k, clipped η c μ k := by
  rw [WeightedShortfall.loss, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_max_of_nonneg _ _ (inv_pos.mpr (hη k)).le, mul_zero, mul_sub,
    inv_mul_cancel_left₀ (hη k).ne', ← div_eq_inv_mul, clipped_apply,
    ← max_sub_sub_left, sub_self, max_comm]

/-- The least nonnegative multiplier for positive weights, nonnegative caps and a feasible
target. Test each weighted cap against the allowed unallocated capacity. For an empty
index type the formula returns zero by the convention for division by zero. -/
def leastMultiplier (η c : ι → ℝ) (X : ℝ) : ℝ :=
  let w := fun k ↦ (η k)⁻¹
  let z := fun k ↦ η k * c k
  let B := (∑ k, c k) - X
  WeightedShortfall.bound w z B (WeightedShortfall.active w z B)

/-- The active weighted caps determine the least nonnegative level that fills the target.
This selects a particular multiplier even when every cap binds. -/
theorem isLeast_multiplier {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ ∑ k, clipped η c μ k = X} (leastMultiplier η c X) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : X = 0 := le_antisymm (by simpa using hX) hX₀
    have ht : leastMultiplier η c X = 0 := by
      simp [leastMultiplier, WeightedShortfall.bound, WeightedShortfall.active]
    rw [ht]
    exact ⟨⟨le_rfl, by simp [h0]⟩, fun _ h ↦ h.1⟩
  have hp : 0 < ∑ k, (η k)⁻¹ :=
    sum_pos (fun k _ ↦ inv_pos.mpr (hη k)) univ_nonempty
  obtain ⟨_, ht, hiff, _⟩ := WeightedShortfall.active_spec (fun k ↦ (η k)⁻¹)
    (fun k ↦ η k * c k) ((∑ k, c k) - X) (fun k ↦ (inv_pos.mpr (hη k)).le)
    (sub_nonneg.mpr hX) hp
  have heq : ∑ k, clipped η c (leastMultiplier η c X) k = X := by
    rw [loss_eq_sum_sub_sum_clipped hη] at ht
    exact sub_right_injective ht
  refine ⟨⟨?_, heq⟩, fun μ hμ ↦ (hiff μ).mp ?_⟩
  · by_contra! hneg
    have hlt : ∑ k, clipped η c (leastMultiplier η c X) k < ∑ k, clipped η c 0 k := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun k _ ↦ ?_
      exact lt_of_le_of_lt (min_le_right _ _)
        ((div_neg_of_neg_of_pos hneg (hη k)).trans_le (clipped_nonneg hη hc le_rfl k))
    rw [heq, clipped_zero hc] at hlt
    exact hX₀.not_gt (by simpa using hlt)
  · rw [loss_eq_sum_sub_sum_clipped hη, hμ.2]

/-- With positive weights, nonnegative caps and `0 ≤ X ≤ ∑ k, c k`, some `μ ≥ 0` makes
the clipped allocation sum to `X`. -/
theorem exists_multiplier {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃ μ, 0 ≤ μ ∧ ∑ k, clipped η c μ k = X :=
  ⟨_, (isLeast_multiplier hη hc hX₀ hX).1⟩

/-- **Feasibility.** A feasible allocation exists iff the caps are nonnegative and
`0 ≤ X ≤ ∑ k, c k`. -/
theorem exists_isFeasible_iff {c : ι → ℝ} {X : ℝ} :
    (∃ v, IsFeasible c X v) ↔ (∀ k, 0 ≤ c k) ∧ 0 ≤ X ∧ X ≤ ∑ k, c k := by
  constructor
  · rintro ⟨v, hv₀, hvc, hvX⟩
    refine ⟨fun k ↦ (hv₀ k).trans (hvc k), ?_, ?_⟩
    · rw [← hvX]
      exact Finset.sum_nonneg fun k _ ↦ hv₀ k
    · rw [← hvX]
      exact Finset.sum_le_sum fun k _ ↦ hvc k
  · rintro ⟨hc, hX₀, hX⟩
    obtain ⟨μ, hμ, hμX⟩ := exists_multiplier (η := fun _ ↦ 1) (fun _ ↦ one_pos) hc hX₀ hX
    exact ⟨_, isFeasible_clipped (fun _ ↦ one_pos) hc hμ hμX⟩

private theorem eq_clipped_of_isOptimal {η c v : ι → ℝ} {μ X : ℝ}
    (hη : ∀ k, 0 < η k) (hv : IsOptimal η c X v)
    (hclip : IsFeasible c X (clipped η c μ)) : v = clipped η c μ := by
  by_contra hne
  have hlt := cost_clipped_lt hη hv.1.2.1 (hv.1.2.2.trans hclip.2.2.symm) hne
  exact (not_lt_of_ge (hv.cost_le hclip)) hlt

/-- With positive weights and nonnegative caps, an allocation is optimal iff it is clipped
at some `μ ≥ 0` and meets the target. Feasibility then implies the bounds on the target. -/
theorem isOptimal_iff {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) :
    IsOptimal η c X v ↔
      ∃ μ, 0 ≤ μ ∧ ∑ k, clipped η c μ k = X ∧ v = clipped η c μ := by
  constructor
  · intro hv
    obtain ⟨-, hX₀, hX⟩ := exists_isFeasible_iff.mp ⟨v, hv.1⟩
    obtain ⟨μ, hμ, hμX⟩ := exists_multiplier hη hc hX₀ hX
    exact ⟨μ, hμ, hμX, eq_clipped_of_isOptimal hη hv (isFeasible_clipped hη hc hμ hμX)⟩
  · rintro ⟨μ, hμ, hμX, rfl⟩
    exact isOptimal_clipped hη hc hμ hμX

/-- With positive weights, nonnegative caps and `0 ≤ X ≤ ∑ k, c k`, there is exactly one
optimal allocation. -/
theorem existsUnique_isOptimal {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃! v, IsOptimal η c X v := by
  obtain ⟨μ, hμ, hμX⟩ := exists_multiplier hη hc hX₀ hX
  exact ⟨clipped η c μ, isOptimal_clipped hη hc hμ hμX, fun _ hw ↦
    eq_clipped_of_isOptimal hη hw (isFeasible_clipped hη hc hμ hμX)⟩

/-- Every feasible allocation at target zero is zero. -/
theorem IsFeasible.eq_zero {c v : ι → ℝ} (hv : IsFeasible c 0 v) : v = 0 := by
  funext k
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv.1 j).mp hv.2.2 k (Finset.mem_univ k)
  simpa using h

/-- Every feasible allocation at total capacity equals the vector of caps. -/
theorem IsFeasible.eq_cap {c v : ι → ℝ} (hv : IsFeasible c (∑ k, c k) v) : v = c := by
  funext k
  have hsum : ∑ j, (c j - v j) = 0 := by
    rw [Finset.sum_sub_distrib, hv.2.2, sub_self]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hv.2.1 j)).mp hsum k
    (Finset.mem_univ k)
  linarith

/-- With positive weights and nonnegative caps, multiplier zero certifies the zero allocation
at target zero. -/
theorem isOptimal_zero {η c : ι → ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k) :
    IsOptimal η c 0 0 := by
  rw [← clipped_zero (η := η) hc]
  refine isOptimal_clipped hη hc le_rfl ?_
  rw [clipped_zero hc]
  simp

/-- With nonnegative caps and any weights, the caps are optimal at total capacity. -/
theorem isOptimal_cap {η c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) :
    IsOptimal η c (∑ k, c k) c := by
  refine isOptimal_iff_forall.mpr ⟨⟨hc, fun _ ↦ le_rfl, rfl⟩, fun w hw ↦ ?_⟩
  rw [hw.eq_cap]

/-- With positive weights, an optimal allocation has a multiplier `μ ≥ 0` bounding `η k * v k`
from above, with equality wherever the cap is slack. -/
theorem IsOptimal.exists_mul_eq {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hv : IsOptimal η c X v) :
    ∃ μ, 0 ≤ μ ∧ (∀ k, v k < c k → η k * v k = μ) ∧ ∀ k, η k * v k ≤ μ := by
  obtain ⟨hc, -, -⟩ := exists_isFeasible_iff.mp ⟨v, hv.1⟩
  obtain ⟨μ, hμ, -, rfl⟩ := (isOptimal_iff hη hc).mp hv
  refine ⟨μ, hμ, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · have hmin : min (c k) (μ / η k) = μ / η k := by
      rcases min_choice (c k) (μ / η k) with h | h
      · exact absurd h (ne_of_lt hk)
      · exact h
    rw [clipped_apply, hmin, mul_div_assoc', mul_div_cancel_left₀ μ (hη k).ne']
  · rw [clipped_apply]
    calc η k * min (c k) (μ / η k) ≤ η k * (μ / η k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (hη k).le
      _ = μ := by rw [mul_div_assoc', mul_div_cancel_left₀ μ (hη k).ne']

/-- With positive weights, an optimal allocation equalizes marginal costs `2 * η k * v k`
across coordinates with slack caps. -/
theorem IsOptimal.mul_eq_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hv : IsOptimal η c X v) {i j : ι} (hi : v i < c i) (hj : v j < c j) :
    η i * v i = η j * v j := by
  obtain ⟨μ, -, hslack, -⟩ := hv.exists_mul_eq hη
  rw [hslack i hi, hslack j hj]

/-- With positive weights, no marginal cost in an optimal allocation exceeds that of a
coordinate with a slack cap. -/
theorem IsOptimal.mul_le_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hv : IsOptimal η c X v) {i j : ι} (hi : v i < c i) :
    η j * v j ≤ η i * v i := by
  obtain ⟨μ, -, hslack, hle⟩ := hv.exists_mul_eq hη
  rw [hslack i hi]
  exact hle j

/-- With positive weights, a positive constant allocation cannot be optimal if two slack
coordinates have unequal weights. -/
theorem not_isOptimal_const {η c : ι → ℝ} {X u : ℝ} (hη : ∀ k, 0 < η k) (hu : 0 < u)
    {i j : ι} (hi : u < c i) (hj : u < c j) (hij : η i ≠ η j) :
    ¬ IsOptimal η c X (fun _ ↦ u) := by
  intro hv
  have h := hv.mul_eq_mul_of_lt_cap hη (i := i) (j := j) hi hj
  exact hij (mul_right_cancel₀ hu.ne' h)

/-- For `V k > 0`, `a > 0`, `ρ ≥ 0` and `0 ≤ X ≤ ρ * ∑ k, V k`, weights `a / V k` and caps
`ρ * V k` give an optimal allocation proportional to `V`. In execution this is a schedule
proportional to expected volume. -/
theorem isOptimal_proportional {V : ι → ℝ} {a ρ X : ℝ} (hV : ∀ k, 0 < V k)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hX₀ : 0 ≤ X) (hX : X ≤ ρ * ∑ k, V k) :
    IsOptimal (fun k ↦ a / V k) (fun k ↦ ρ * V k) X
      (fun k ↦ X / (∑ j, V j) * V k) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hX0 : X = 0 := le_antisymm (by simpa using hX) hX₀
    subst hX0
    refine isOptimal_iff_forall.mpr ⟨⟨isEmptyElim, isEmptyElim, by simp⟩, fun w _ ↦ ?_⟩
    simp [cost]
  have hS : 0 < ∑ j, V j := Finset.sum_pos (fun j _ ↦ hV j) Finset.univ_nonempty
  have hrate : X / ∑ j, V j ≤ ρ := by
    rw [div_le_iff₀ hS]
    linarith
  have heq : (fun k ↦ X / (∑ j, V j) * V k) =
      clipped (fun k ↦ a / V k) (fun k ↦ ρ * V k) (a * X / ∑ j, V j) := by
    funext k
    have hk : a * X / (∑ j, V j) / (a / V k) = X / (∑ j, V j) * V k := by
      have := (hV k).ne'
      have := ha.ne'
      have := hS.ne'
      field_simp
    rw [clipped_apply, hk,
      min_eq_right (mul_le_mul_of_nonneg_right hrate (hV k).le)]
  rw [heq]
  refine isOptimal_clipped (fun k ↦ div_pos ha (hV k))
    (fun k ↦ mul_nonneg hρ (hV k).le) (div_nonneg (mul_nonneg ha.le hX₀) hS.le) ?_
  rw [← heq]
  change ∑ k, X / (∑ j, V j) * V k = X
  rw [← Finset.mul_sum]
  have := hS.ne'
  field_simp

end QuadraticKnapsack
