/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous separable quadratic knapsack

Given positive weights `η : ι → ℝ`, caps `c : ι → ℝ` and a target `X`, minimize
`∑ k, η k * (v k) ^ 2` over allocations `v` with `0 ≤ v k ≤ c k` for every `k` and
`∑ k, v k = X`. The optimum is the clipped allocation `k ↦ min (c k) (μ / η k)` at a multiplier
`μ ≥ 0` (the water-filling solution).

## Main results

* `exists_isFeasible_iff`: a feasible allocation exists iff every cap is nonnegative and
  `0 ≤ X ≤ ∑ k, c k`.
* `cost_sub_cost_eq`: an exact loss identity. If `v = clipped η c μ`, then any allocation `w`
  with the same total costs
  `∑ k, η k * (w k - v k) ^ 2 + 2 * ∑ k, (μ - η k * v k) * (v k - w k)` more than `v`.
  Under the caps both sums are nonnegative, so the multiplier `μ` is a certificate of optimality
  (`isOptimal_clipped`), and the identity gives the exact loss of any other allocation.
* `isOptimal_iff`: for nonnegative caps, an allocation is optimal iff it is `clipped η c μ` for
  some `μ ≥ 0` at which it meets the target; `existsUnique_isOptimal` states existence and
  uniqueness when a feasible allocation exists. The multiplier comes from the intermediate value
  theorem. The allocation is unique; the multiplier need not be.
* `isOptimal_zero`, `isOptimal_cap`: the endpoint targets. At `X = 0` the zero allocation is the
  only feasible one (multiplier `0`); at full capacity the caps are.
* `IsOptimal.mul_eq_mul_of_lt_cap`, `IsOptimal.mul_le_mul_of_lt_cap`: an optimal allocation
  equalizes `η k * v k`, half the marginal cost `2 * η k * v k`, across coordinates whose cap is
  slack, and capped coordinates have `η k * v k` at most that level. The multiplier `μ` is this
  common level, half the common marginal cost.
* `not_isOptimal_const`: with positive weights, a positive constant allocation is suboptimal if two
  coordinates have slack caps and unequal weights.
* `isOptimal_proportional`: with weights `a / V k` and caps `ρ * V k`, the optimum is
  proportional to `V`.

The label type `ι` is any finite type, including an empty one. Optimality is stated with Mathlib's
`IsMinOn` over the feasible set.

## Reading as optimal execution

Selling a fixed order of `X` shares over trading periods `k`, risk-neutrally, with known linear
temporary-impact coefficients `η k` and participation caps `c k`, is a capped, period-dependent
adaptation of Almgren and Chriss (2001, §1.5 and §2.1). Their constant-coefficient baseline has a
uniform optimum. Then `not_isOptimal_const` says: with positive weights, a positive constant
allocation is suboptimal if two coordinates have slack caps and unequal weights. At zero target,
uniform slicing is optimal even with unequal weights and slack caps. And `isOptimal_proportional`,
with `η k = a / V k` for expected volume `V k` and `c k = ρ * V k` for a participation rate `ρ`,
says the optimum is VWAP. The worked example is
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

open Finset

variable {ι : Type*}

/-- The clipped allocation at multiplier `μ`: each coordinate takes `μ / η k`, the amount at which
its half-marginal cost `η k * v k` equals `μ`, clipped at its cap `c k`. -/
def clipped (η c : ι → ℝ) (μ : ℝ) : ι → ℝ := fun k ↦ min (c k) (μ / η k)

theorem clipped_apply (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clipped η c μ k = min (c k) (μ / η k) := rfl

theorem clipped_le_cap (η c : ι → ℝ) (μ : ℝ) (k : ι) :
    clipped η c μ k ≤ c k :=
  min_le_left _ _

theorem clipped_nonneg {η c : ι → ℝ} {μ : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hμ : 0 ≤ μ) (k : ι) : 0 ≤ clipped η c μ k :=
  le_min (hc k) (div_nonneg hμ (hη k).le)

/-- At multiplier `0` the clipped allocation is zero. -/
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

/-- The clipped allocation is feasible as soon as it meets the target. -/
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

/-- One coordinate's multiplier term is nonnegative when `w` is at most the cap. -/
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

/-- **Certificate of optimality.** A multiplier `μ ≥ 0` at which the clipped allocation sums to
`X` certifies that this allocation is optimal. -/
theorem isOptimal_clipped {η c : ι → ℝ} {μ X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hμ : 0 ≤ μ) (hX : ∑ k, clipped η c μ k = X) :
    IsOptimal η c X (clipped η c μ) := by
  refine isOptimal_iff_forall.mpr ⟨isFeasible_clipped hη hc hμ hX, fun w hw ↦ ?_⟩
  have h := sum_sq_le_cost_sub hη hw.2.1 (hw.2.2.trans hX.symm)
  have hnonneg : 0 ≤ ∑ k, η k * (w k - clipped η c μ k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (sq_nonneg _)
  linarith

/-- Any allocation that respects the caps, has the same total, and differs from the clipped
allocation costs strictly more. -/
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

/-- **Existence of the multiplier.** If the caps are nonnegative and can absorb the target, some
`μ ≥ 0` makes the clipped allocation sum to `X`. -/
theorem exists_multiplier {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k)
    (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃ μ, 0 ≤ μ ∧ ∑ k, clipped η c μ k = X := by
  set M := ∑ k, η k * c k with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k).le (hc k)
  have hcont : Continuous fun μ : ℝ ↦ ∑ k, clipped η c μ k :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.min (continuous_id.div_const (η k))
  have h0 : ∑ k, clipped η c 0 k = 0 := by
    rw [clipped_zero hc]
    simp
  have hcap : clipped η c M = c := (clipped_eq_cap_iff hη).mpr fun k ↦
    Finset.single_le_sum (f := fun j ↦ η j * c j)
      (fun j _ ↦ mul_nonneg (hη j).le (hc j)) (Finset.mem_univ k)
  have hMval : ∑ k, clipped η c M k = ∑ k, c k := by rw [hcap]
  obtain ⟨μ, ⟨hμ₀, -⟩, hμ⟩ :=
    intermediate_value_Icc hM hcont.continuousOn ⟨h0.symm ▸ hX₀, hMval.symm ▸ hX⟩
  exact ⟨μ, hμ₀, hμ⟩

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

/-- **Characterization.** For nonnegative caps, an allocation is optimal iff it is the clipped
allocation at some multiplier `μ ≥ 0` at which it sums to `X`. No bounds on the target are
assumed: an optimal allocation is feasible, which forces `0 ≤ X ≤ ∑ k, c k`. -/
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

/-- **Existence and uniqueness.** When a feasible allocation exists, exactly one allocation is
optimal. -/
theorem existsUnique_isOptimal {η c : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hc : ∀ k, 0 ≤ c k) (hX₀ : 0 ≤ X) (hX : X ≤ ∑ k, c k) :
    ∃! v, IsOptimal η c X v := by
  obtain ⟨μ, hμ, hμX⟩ := exists_multiplier hη hc hX₀ hX
  exact ⟨clipped η c μ, isOptimal_clipped hη hc hμ hμX, fun _ hw ↦
    eq_clipped_of_isOptimal hη hw (isFeasible_clipped hη hc hμ hμX)⟩

/-- With target `0`, the zero allocation is the only feasible one. -/
theorem IsFeasible.eq_zero {c v : ι → ℝ} (hv : IsFeasible c 0 v) : v = 0 := by
  funext k
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv.1 j).mp hv.2.2 k (Finset.mem_univ k)
  simpa using h

/-- With target equal to total capacity, the caps are the only feasible allocation. -/
theorem IsFeasible.eq_cap {c v : ι → ℝ} (hv : IsFeasible c (∑ k, c k) v) : v = c := by
  funext k
  have hsum : ∑ j, (c j - v j) = 0 := by
    rw [Finset.sum_sub_distrib, hv.2.2, sub_self]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hv.2.1 j)).mp hsum k
    (Finset.mem_univ k)
  linarith

/-- **Zero target.** The zero allocation is optimal for target `0`, certified by multiplier `0`. -/
theorem isOptimal_zero {η c : ι → ℝ} (hη : ∀ k, 0 < η k) (hc : ∀ k, 0 ≤ c k) :
    IsOptimal η c 0 0 := by
  rw [← clipped_zero (η := η) hc]
  refine isOptimal_clipped hη hc le_rfl ?_
  rw [clipped_zero hc]
  simp

/-- **Full capacity.** The caps are optimal for target `∑ k, c k`, being the only feasible
allocation. -/
theorem isOptimal_cap {η c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) :
    IsOptimal η c (∑ k, c k) c := by
  refine isOptimal_iff_forall.mpr ⟨⟨hc, fun _ ↦ le_rfl, rfl⟩, fun w hw ↦ ?_⟩
  rw [hw.eq_cap]

/-- In an optimal allocation, every coordinate with a slack cap has `η k * v k`, half its marginal
cost, equal to a common multiplier `μ ≥ 0`, which bounds `η k * v k` at every coordinate. -/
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

/-- An optimal allocation equalizes `η k * v k`, and hence the marginal cost `2 * η k * v k`,
across coordinates whose cap is slack. -/
theorem IsOptimal.mul_eq_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hv : IsOptimal η c X v) {i j : ι} (hi : v i < c i) (hj : v j < c j) :
    η i * v i = η j * v j := by
  obtain ⟨μ, -, hslack, -⟩ := hv.exists_mul_eq hη
  rw [hslack i hi, hslack j hj]

/-- In an optimal allocation, no coordinate has marginal cost above that of a coordinate with a
slack cap; in particular, capped coordinates have `η k * v k` at most the multiplier. -/
theorem IsOptimal.mul_le_mul_of_lt_cap {η c v : ι → ℝ} {X : ℝ} (hη : ∀ k, 0 < η k)
    (hv : IsOptimal η c X v) {i j : ι} (hi : v i < c i) :
    η j * v j ≤ η i * v i := by
  obtain ⟨μ, -, hslack, hle⟩ := hv.exists_mul_eq hη
  rw [hslack i hi]
  exact hle j

/-- **Constant allocations.** With positive weights, a positive constant allocation is suboptimal
if two coordinates have slack caps and unequal weights. In the execution reading, uniform slicing
is then not optimal. At zero target, uniform slicing is optimal even with unequal weights and
slack caps. -/
theorem not_isOptimal_const {η c : ι → ℝ} {X u : ℝ} (hη : ∀ k, 0 < η k) (hu : 0 < u)
    {i j : ι} (hi : u < c i) (hj : u < c j) (hij : η i ≠ η j) :
    ¬ IsOptimal η c X (fun _ ↦ u) := by
  intro hv
  have h := hv.mul_eq_mul_of_lt_cap hη (i := i) (j := j) hi hj
  exact hij (mul_right_cancel₀ hu.ne' h)

/-- **Proportional allocation.** With weights `η k = a / V k` and caps `c k = ρ * V k` for a
positive vector `V`, the optimal allocation is `X / ∑ j, V j` times `V`, and no cap binds below
the feasibility limit. In the execution reading (`V` expected volume, `ρ` a participation rate),
this is VWAP. -/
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
