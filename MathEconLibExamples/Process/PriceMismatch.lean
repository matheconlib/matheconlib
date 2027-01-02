/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Plant decisions under inconsistent internal prices

A firm has shared resource limits and bounded production rates. Managers use
reported per-unit charges, possibly different from the resource cost at a
common audit price. Local comparisons can include optimization errors.
No concavity or existence of supporting prices is required.
-/

@[expose] public section

namespace MathEconLibExamples.PriceMismatch

variable {I R : Type*}

/-- Maximum extra incentive to move from x when the reported charge exceeds
the audit charge by d. The two directions use different amounts of headroom. -/
noncomputable def penalty (d c x : ℝ) : ℝ := max (d * (c - x)) (d * (0 - x))

/-- The adjustment is exact over the feasible rate interval. -/
theorem penalty_greatest (d x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest {g | ∃ t ∈ Set.Icc 0 c, g = d * (t - x)} (penalty d c x) := by
  constructor
  · unfold penalty
    rcases le_total (d * (c - x)) (d * (0 - x)) with h | h
    · exact ⟨0, ⟨le_rfl, hc⟩, max_eq_right h⟩
    · exact ⟨c, ⟨hc, le_rfl⟩, max_eq_left h⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total 0 d with hd | hd
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 le_rfl) hd)
    · exact le_max_of_le_right (mul_le_mul_of_nonpos_left (sub_le_sub ht.1 le_rfl) hd)

variable [Fintype I] [Fintype R]

/-- Resource charge for one unit of plant i's output. -/
noncomputable def audit (A : R → I → ℝ) (p : R → ℝ) (i : I) : ℝ :=
  ∑ j, p j * A j i

/-- Unused resources valued at the audit prices. -/
noncomputable def slack (A : R → I → ℝ) (p b : R → ℝ) (x : I → ℝ) : ℝ :=
  ∑ j, p j * (b j - ∑ i, A j i * x i)

/-- Feasibility at the common resource limits. -/
def feasible (A : R → I → ℝ) (b : R → ℝ) (c x : I → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc 0 (c i)) ∧ ∀ j, ∑ i, A j i * x i ≤ b j

variable {A : R → I → ℝ} {p b : R → ℝ} {x y c r e : I → ℝ} {v : I → ℝ → ℝ}

/-- Accounting for a change in the production plan. -/
theorem repricing (A : R → I → ℝ) (p b : R → ℝ) (x y : I → ℝ) :
    ∑ i, audit A p i * (y i - x i) = slack A p b x - slack A p b y := by
  simp only [slack, audit, Finset.sum_mul, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_assoc]
  rw [Finset.sum_comm (f := fun i j ↦ p j * (A j i * y i)),
    Finset.sum_comm (f := fun i j ↦ p j * (A j i * x i))]
  ring

/-- Bound any feasible improvement by priced slack, local errors and the
directional charge mismatch. The comparison is valid at any nonnegative prices. -/
theorem gain_bound (hp : ∀ j, 0 ≤ p j) (hx : feasible A b c x) (hy : feasible A b c y)
    (h : ∀ i, ∀ t ∈ Set.Icc 0 (c i), v i t - r i * t ≤ v i (x i) - r i * x i + e i) :
    (∑ i, v i (y i)) - ∑ i, v i (x i) ≤ slack A p b x +
      ∑ i, (e i + penalty (r i - audit A p i) (c i) (x i)) := by
  have hl (i : I) : v i (y i) - v i (x i) ≤ audit A p i * (y i - x i) +
      (e i + penalty (r i - audit A p i) (c i) (x i)) := by
    have hk := penalty_greatest (r i - audit A p i) (x i) ((hx.1 i).1.trans (hx.1 i).2)
    have hu := hk.2 (show (r i - audit A p i) * (y i - x i) ∈ _ from ⟨y i, hy.1 i, rfl⟩)
    linarith [h i _ (hy.1 i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hl i
  rw [Finset.sum_add_distrib, repricing A p b, Finset.sum_sub_distrib] at hs
  have hz : 0 ≤ slack A p b y :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (sub_nonneg.mpr (hy.2 j))
  linarith

/-- Two plants share one unit of water. Each manager is exactly optimal at
their own charge. Reallocation gains the entire mismatch despite zero slack. -/
theorem sharp {d : ℝ} (hd : 0 ≤ d) :
    let A := fun (_ : Unit) (_ : Bool) ↦ (1 : ℝ)
    let x := fun i : Bool ↦ if i then (0 : ℝ) else 1
    let y := fun i : Bool ↦ if i then (1 : ℝ) else 0
    let r := fun i : Bool ↦ if i then 2 + d else 2
    let f := fun i t ↦ r i * t
    feasible A (fun _ ↦ 1) (fun _ ↦ 1) x ∧ feasible A (fun _ ↦ 1) (fun _ ↦ 1) y ∧
    (∀ i t, f i t - r i * t ≤ f i (x i) - r i * x i) ∧
    slack A (fun _ ↦ 2) (fun _ ↦ 1) x = 0 ∧
    (∑ i, f i (y i)) - (∑ i, f i (x i)) = d ∧
    (∑ i, penalty (r i - audit A (fun _ ↦ 2) i) 1 (x i)) = d := by
  norm_num [feasible, Set.mem_Icc, Bool.forall_bool, slack, penalty, audit, max_eq_left hd]

end MathEconLibExamples.PriceMismatch
