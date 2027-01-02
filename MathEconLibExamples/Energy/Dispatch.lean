/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
import MathEconLib.Optimization.CappedDispatch
import MathEconLibExamples.Process.MaterialBalance
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-!
# Electricity dispatch at a single node

A system operator meets inelastic demand with divisible generation at constant marginal
cost. A supplied clearing price and dispatch certify all least-cost schedules, even with
ties or negative bids. Changing the load gives a bound on incremental system cost.
There are no start-up costs, losses, ramp limits or transmission constraints.

Each unit delivers one unit of power per unit of activity. The one-row material
balance gives the cost and price comparisons. Maximizing the negative of generation
cost at a fixed load gives a clearing price at every optimum. With nonnegative
capacities a clearing dispatch exists exactly between zero and total capacity,
including both endpoints.
-/

@[expose] public section

namespace MathEconLibExamples.Dispatch

open MathEconLib MathEconLib.Preferences

variable {G : Type*} [Fintype G]

/-- A feasible schedule respects the nameplate capacities and balances load. -/
def feasible (cap : G → ℝ) (load : ℝ) : Set (G → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc 0 (cap i)) ∧ ∑ i, x i = load}

/-- Total generation cost in the settlement period. -/
noncomputable def cost (c x : G → ℝ) : ℝ := ∑ i, c i * x i

/-- Units below price run at capacity and units above price stay off. -/
def Supports {ι : Type*} (c cap : ι → ℝ) (p : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, (c i < p → x i = cap i) ∧ (p < c i → x i = 0)

variable {c cap x y : G → ℝ} {p d e : ℝ}

private theorem material_feasible (cap : G → ℝ) (d : ℝ) :
    MaterialBalance.feasible (fun _ : Unit ↦ fun _ ↦ 1) (fun _ ↦ d) cap = feasible cap d := by
  ext z
  simp [MaterialBalance.feasible, feasible]

omit [Fintype G] in
private theorem material_supports :
    MaterialBalance.Supports (fun _ : Unit ↦ fun _ ↦ 1) cap c (fun _ ↦ p) x ↔
      Supports c cap p x := by
  simp [MaterialBalance.Supports, MaterialBalance.reduced, Supports, sub_pos, sub_neg, and_comm]

/-- Subtract the cost of the load change at price `p` to isolate redispatch costs. -/
theorem cost_gap (c : G → ℝ) (p : ℝ) (hx : x ∈ feasible cap d) (hy : y ∈ feasible cap e) :
    cost c y - cost c x - p * (e - d) = ∑ i, (c i - p) * (y i - x i) := by
  rw [← material_feasible] at hx hy
  simpa [MaterialBalance.reduced, MaterialBalance.cost, cost] using
    MaterialBalance.gap c (fun _ ↦ p) hx hy

/-- At the initial price, the bill for extra load is a lower bound on extra cost. -/
theorem price_mul_le_cost_sub (hx : x ∈ feasible cap d) (hs : Supports c cap p x)
    (hy : y ∈ feasible cap e) : p * (e - d) ≤ cost c y - cost c x := by
  rw [← material_feasible] at hx hy
  simpa [MaterialBalance.cost, cost] using
    MaterialBalance.delivery_bound hx (material_supports.mpr hs) hy

/-- Higher demand cannot clear at a lower price, even with nonunique prices. -/
theorem price_mono {q : ℝ} (hx : x ∈ feasible cap d) (hs : Supports c cap p x)
    (hy : y ∈ feasible cap e) (ht : Supports c cap q y) (h : d < e) : p ≤ q := by
  rw [← material_feasible] at hx hy
  have hm : 0 ≤ (q - p) * (e - d) := by
    simpa using MaterialBalance.price_mono hx (material_supports.mpr hs) hy
      (material_supports.mpr ht)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hm (sub_pos.mpr h))

/-- Given one supported schedule, the same price characterizes every cost minimizer. -/
theorem mem_maximizers_iff (hx : x ∈ feasible cap d) (hs : Supports c cap p x) :
    y ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost c z) (feasible cap d) ↔
      y ∈ feasible cap d ∧ Supports c cap p y := by
  rw [← material_feasible] at hx
  simpa only [material_feasible, material_supports, MaterialBalance.cost, cost] using
    MaterialBalance.mem_maximizers_iff (y := y) hx (material_supports.mpr hs)

private theorem fixed_eq (cap : G → ℝ) (d : ℝ) :
    CappedDispatch.fixed cap d = feasible cap d := by
  ext z
  simp only [CappedDispatch.fixed, feasible, Set.mem_ofPred_eq, Set.mem_Icc, forall_and, and_assoc]

/-- Every least-cost dispatch has a clearing price. Negating the bids and the price
turns cost minimization into fixed-input profit maximization. -/
theorem exists_supporting_price
    (hx : x ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -cost c z) (feasible cap d)) :
    ∃ p, Supports c cap p x := by
  obtain ⟨hf, ho⟩ := (Choice.mem_maximizers_ofUtility _).mp hx
  have hp : IsMaxOn (CappedDispatch.profit (-c)) (CappedDispatch.fixed cap d) x := by
    rw [fixed_eq]
    intro z hz
    simpa only [CappedDispatch.profit, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, cost]
      using ho hz
  obtain ⟨r, hr⟩ := (CappedDispatch.fixed_iff (by rwa [fixed_eq])).mp hp
  refine ⟨-r, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
  · refine (hf.1 i).2.antisymm (le_of_not_gt fun h ↦ (hr.1 i h).not_gt ?_)
    simpa using neg_lt_neg hi
  · refine le_antisymm (le_of_not_gt fun h ↦ (hr.2 i h).not_gt ?_) (hf.1 i).1
    simpa using neg_lt_neg hi

/-- A clearing dispatch exists exactly for nonnegative capacities and a load
between zero and total capacity. Bids may tie or be negative. -/
theorem exists_supported_iff (c cap : G → ℝ) (d : ℝ) :
    (∃ x ∈ feasible cap d, ∃ p, Supports c cap p x) ↔
      (∀ i, 0 ≤ cap i) ∧ 0 ≤ d ∧ d ≤ ∑ i, cap i := by
  rw [← QuadraticKnapsack.exists_isFeasible_iff]
  constructor
  · rintro ⟨x, hx, _⟩
    rw [← fixed_eq] at hx
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hf : x ∈ feasible cap d := by rw [← fixed_eq]; exact hx
    have hc : IsCompact (feasible cap d) := by
      have he : feasible cap d = Set.Icc 0 cap ∩ {z | ∑ i, z i = d} := by
        ext z
        simp [feasible, Pi.le_def, forall_and]
      rw [he]
      exact isCompact_Icc.inter_right
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
    have hcont : Continuous (fun z ↦ -cost c z) :=
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).neg
    obtain ⟨y, hy, ho⟩ := hc.exists_isMaxOn ⟨x, hf⟩ hcont.continuousOn
    exact ⟨y, hy, exists_supporting_price ⟨hy, ho⟩⟩

/-- At price 50 the cheap unit is full and the marginal unit supplies the last 2 MWh. -/
example : (fun i : Bool ↦ if i then (4 : ℝ) else 2) ∈ Choice.maximizers
    (Preference.ofUtility fun z ↦ -cost (fun i ↦ if i then 20 else 50) z)
      (feasible (fun _ ↦ 4) 6) := by
  let x : Bool → ℝ := fun i ↦ if i then 4 else 2
  have hx : x ∈ feasible (fun _ ↦ 4) 6 := by
    constructor
    · intro i
      cases i <;> norm_num [x]
    · norm_num [x, show (Finset.univ : Finset Bool) = {true, false} by decide]
  have hs : Supports (fun i ↦ if i then 20 else 50) (fun _ ↦ 4) 50 x := by
    intro i
    cases i <;> norm_num [x]
  exact (mem_maximizers_iff hx hs).mpr ⟨hx, hs⟩

/-- At the same load, two distinct prices can support the same full unit. -/
example : (fun _ : Unit ↦ (1 : ℝ)) ∈ feasible (fun _ ↦ 1) 1 ∧
    ∀ p : ℝ, -3 ≤ p → Supports (fun _ : Unit ↦ -3) (fun _ ↦ 1) p (fun _ ↦ 1) := by
  refine ⟨by simp [feasible], fun p hp i ↦ ⟨fun _ ↦ rfl, fun h ↦ (hp.not_gt h).elim⟩⟩

/-- Two generators tied at a negative bid can clear any load from zero to full capacity. -/
example (d : ℝ) (hd : d ∈ Set.Icc 0 2) :
    ∃ x ∈ feasible (fun _ : Bool ↦ 1) d,
      ∃ p, Supports (fun _ ↦ -3) (fun _ ↦ 1) p x := by
  apply (exists_supported_iff _ _ _).mpr
  exact ⟨fun _ ↦ zero_le_one, hd.1, by simpa [Fintype.sum_bool, one_add_one_eq_two] using hd.2⟩

/-- Even an empty fleet clears the zero load. -/
example (c cap : Empty → ℝ) : ∃ x ∈ feasible cap 0, ∃ p, Supports c cap p x := by
  rw [exists_supported_iff]
  simp

end MathEconLibExamples.Dispatch
