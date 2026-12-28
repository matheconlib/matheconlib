/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.ComparativeStatics
public import MathEconLibExamples.Process.ChainExpansion
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.NormNum

/-!
# Throughput choice after a cut in expansion prices

In a series production chain, a firm chooses throughput from a common menu and
buys the capacity additions needed at each stage. Installed capacities and the
revenue schedule are fixed. Unit prices are nonnegative and may fall at several
stages at once.

Topkis's partial optimization theorem transfers the joint inequality for stage
expenditure to the attained expansion cost. The incremental cost of higher
throughput then falls weakly after a stagewise price cut. As a consequence,
optimal targets increase in the strong set order, retaining every maximizing
target. The comparison permits ties and makes no assumption about attainment of
optimal throughput on an arbitrary output menu.

The two-stage example has capacities 4 and 5. Cutting prices from (3, 2) to (2, 1)
lowers the extra cost of raising throughput from 5 to 6 from 5 to 3. With an extra
4 in revenue at throughput 6, the unique optimum on this two-target menu rises
from 5 to 6.

See `MathEconLib.ComparativeStatics.Topkis` for the source and statement of the
partial optimization theorem.
-/

@[expose] public section

namespace MathEconLibExamples.ChainExpansion

open MathEconLib MathEconLib.Choice MathEconLib.ComparativeStatics
open scoped NNReal

variable {I : Type*}

private abbrev ThroughputPrices (I : Type*) := ℝ × (I → ℝ≥0)ᵒᵈ

private theorem feasibleGraph_isSublattice (c : I → ℝ) :
    IsSublattice {a : (I → ℝ) × ThroughputPrices I | a.1 ∈ feasible c a.2.1} := by
  have hmono (i : I) : Monotone (fun q ↦ required c q i) :=
    fun _ _ h ↦ max_le_max le_rfl (sub_le_sub_right h _)
  constructor
  · intro a ha b hb
    change a.1 ∈ feasible c a.2.1 at ha
    change b.1 ∈ feasible c b.2.1 at hb
    apply feasible_iff.mpr
    intro i
    change required c (a.2.1 ⊔ b.2.1) i ≤ a.1 i ⊔ b.1 i
    rcases le_total a.2.1 b.2.1 with h | h
    · rw [sup_eq_right.mpr h]
      exact (feasible_iff.mp hb i).trans le_sup_right
    · rw [sup_eq_left.mpr h]
      exact (feasible_iff.mp ha i).trans le_sup_left
  · intro a ha b hb
    change a.1 ∈ feasible c a.2.1 at ha
    change b.1 ∈ feasible c b.2.1 at hb
    apply feasible_iff.mpr
    intro i
    change required c (a.2.1 ⊓ b.2.1) i ≤ a.1 i ⊓ b.1 i
    exact le_inf ((hmono i inf_le_left).trans (feasible_iff.mp ha i))
      ((hmono i inf_le_right).trans (feasible_iff.mp hb i))

variable [Fintype I]

/-- The expansion expenditure at the componentwise least plan for throughput `q`. -/
noncomputable def leastCost (c : I → ℝ) (p : I → ℝ≥0) (q : ℝ) : ℝ :=
  cost (fun i ↦ p i) (required c q)

/-- Revenue from throughput `q` less the least expenditure needed to expand capacity. -/
noncomputable def profit (c : I → ℝ) (revenue : ℝ → ℝ) (p : I → ℝ≥0) (q : ℝ) : ℝ :=
  revenue q - leastCost c p q

private noncomputable def expansionCostDual (a : (I → ℝ) × ThroughputPrices I) : ℝᵒᵈ :=
  OrderDual.toDual (cost (fun i ↦ OrderDual.ofDual a.2.2 i) a.1)

private theorem expansionCostDual_supermodular (a b : (I → ℝ) × ThroughputPrices I) :
    expansionCostDual a + expansionCostDual b ≤
      expansionCostDual (a ⊔ b) + expansionCostDual (a ⊓ b) := by
  -- The join pairs the larger addition with the lower stage price.
  change cost (fun i ↦ OrderDual.ofDual (a ⊔ b).2.2 i) (a ⊔ b).1 +
      cost (fun i ↦ OrderDual.ofDual (a ⊓ b).2.2 i) (a ⊓ b).1 ≤
    cost (fun i ↦ OrderDual.ofDual a.2.2 i) a.1 +
      cost (fun i ↦ OrderDual.ofDual b.2.2 i) b.1
  simp only [cost, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let p := OrderDual.ofDual a.2.2 i
  let p' := OrderDual.ofDual b.2.2 i
  let x := a.1 i
  let x' := b.1 i
  change (↑(p ⊓ p') : ℝ) * (x ⊔ x') + (↑(p ⊔ p') : ℝ) * (x ⊓ x') ≤
    (p : ℝ) * x + (p' : ℝ) * x'
  rcases le_total x x' with h | h <;> rcases le_total p p' with hp | hp
  · rw [inf_eq_left.mpr hp, sup_eq_right.mpr hp, sup_eq_right.mpr h, inf_eq_left.mpr h]
    exact mul_add_mul_le_mul_add_mul (show (p : ℝ) ≤ p' from hp) h
  · rw [inf_eq_right.mpr hp, sup_eq_left.mpr hp, sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [inf_eq_left.mpr hp, sup_eq_right.mpr hp, sup_eq_left.mpr h, inf_eq_right.mpr h]
  · rw [inf_eq_right.mpr hp, sup_eq_left.mpr hp, sup_eq_left.mpr h, inf_eq_right.mpr h]
    exact (mul_add_mul_le_mul_add_mul (show (p' : ℝ) ≤ p from hp) h).trans_eq (add_comm _ _)

private theorem leastCost_isGreatest_dual (c : I → ℝ) (t : ThroughputPrices I) :
    IsGreatest ((fun x ↦ expansionCostDual (x, t)) '' feasible c t.1)
      (OrderDual.toDual (leastCost c (OrderDual.ofDual t.2) t.1)) := by
  refine ⟨⟨required c t.1, required_feasible c t.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact minimum_cost (fun i ↦ (OrderDual.ofDual t.2 i).coe_nonneg) hx

/-- The extra expansion cost of a higher throughput grows weakly with each unit price. -/
theorem leastCost_increasingDifferences (c : I → ℝ) {p p' : I → ℝ≥0} (hp : p ≤ p')
    {q q' : ℝ} (hq : q ≤ q') :
    leastCost c p q' + leastCost c p' q ≤ leastCost c p' q' + leastCost c p q := by
  have h := supermodular_of_isGreatest_image (V := ℝᵒᵈ) (g := expansionCostDual)
    (feasibleGraph_isSublattice c) (fun a b _ _ ↦ expansionCostDual_supermodular a b)
    (leastCost_isGreatest_dual c)
  exact increasingDifferences_of_supermodular_prod h
    (t := OrderDual.toDual p') (t' := OrderDual.toDual p) hq hp

/-- A stagewise price cut raises the set of optimal throughput targets in the strong set order
when capacities, revenue, and the output menu remain fixed. -/
theorem optimalThroughput_strongSetLE_of_prices_le (c : I → ℝ) (revenue : ℝ → ℝ)
    {p p' : I → ℝ≥0} (hp : p' ≤ p) (S : Set ℝ) :
    StrongSetLE (ChoiceFunction.ofValue (profit c revenue p) S)
      (ChoiceFunction.ofValue (profit c revenue p') S) := by
  refine strongSetLE_ofValue_of_supermodular
    (f := fun q (t : (I → ℝ≥0)ᵒᵈ) ↦ profit c revenue (OrderDual.ofDual t) q)
    ?_ ?_ hp (strongSetLE_self_iff.mpr (LinearOrder.isSublattice S))
  · intro t x y
    rcases le_total x y with h | h
    · simp only [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm, le_refl]
    · simp only [sup_eq_left.mpr h, inf_eq_right.mpr h, le_refl]
  · intro x y t t' hxy ht
    have h := leastCost_increasingDifferences c (p := OrderDual.ofDual t')
      (p' := OrderDual.ofDual t) ht hxy
    simpa only [profit, sub_add_sub_comm] using sub_le_sub_left h (revenue y + revenue x)

private theorem ofValue_pair_eq_singleton {A B : Type*} [Preorder B] {u : A → B}
    {a b : A} (h : u b < u a) :
    ChoiceFunction.ofValue u {a, b} = {a} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · rw [ChoiceFunction.mem_ofValue]
    refine ⟨by simp, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact h.le
  · intro z hz
    rw [ChoiceFunction.mem_ofValue] at hz
    have hz' := hz.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · exact rfl
    · exact (not_le_of_gt h (hz.2 (by simp))).elim

/-- With an extra four units of revenue at throughput six, the unique optimal target rises
from five to six when the two stage prices fall. -/
theorem twoStage_priceCut :
    let c : Bool → ℝ := fun i ↦ if i then 4 else 5
    let p : Bool → ℝ≥0 := fun i ↦ if i then 3 else 2
    let p' : Bool → ℝ≥0 := fun i ↦ if i then 2 else 1
    let revenue : ℝ → ℝ := fun q ↦ if q = 6 then 4 else 0
    let S : Set ℝ := {5, 6}
    ChoiceFunction.ofValue (profit c revenue p) S = {5} ∧
      ChoiceFunction.ofValue (profit c revenue p') S = {6} ∧
      StrongSetLE ({5} : Set ℝ) {6} := by
  intro c p p' revenue S
  have hbefore : ChoiceFunction.ofValue (profit c revenue p) S = {5} :=
    ofValue_pair_eq_singleton
      (by norm_num [profit, leastCost, revenue, c, p, cost, required, max_def])
  have hafter : ChoiceFunction.ofValue (profit c revenue p') S = {6} := by
    change ChoiceFunction.ofValue (profit c revenue p') {5, 6} = {6}
    rw [Set.pair_comm (5 : ℝ) 6]
    exact ofValue_pair_eq_singleton
      (by norm_num [profit, leastCost, revenue, c, p', cost, required, max_def])
  have hp : p' ≤ p := by
    intro i
    cases i <;> norm_num [p', p]
  have horder := optimalThroughput_strongSetLE_of_prices_le c revenue hp S
  exact ⟨hbefore, hafter, by simpa only [hbefore, hafter] using horder⟩

end MathEconLibExamples.ChainExpansion
