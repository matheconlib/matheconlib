/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Interbank clearing with proportional repayments

A bank with external cash and incoming payments repays up to the face value of its debt.
The entry share j i is the fraction of j's repayment due to i. Any residual goes to
outside creditors. A payment floor represents a public guarantee, with zero giving
ordinary clearing. Equality at face value counts as solvency.

Adapted from the payment equation in Eisenberg and Noe (2001), Systemic Risk in
Financial Systems, https://doi.org/10.1287/mnsc.47.2.236.9835. Strict leakage at every
bank is a sufficient condition for uniqueness. No bankruptcy costs or asset sales.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.InterbankClearing

variable {I : Type*} [Fintype I] (share : I → I → ℝ) (face cash floor : I → ℝ)

/-- Receipts at each bank. The debtor indexes the row. -/
def receipts (p : I → ℝ) (i : I) := ∑ j, share j i * p j

/-- Repayment implied by receipts and the guarantee. -/
def step (p : I → ℝ) (i : I) :=
  min (face i) (max (floor i) (cash i + receipts share p i))

/-- Clearing in the feasible payment box. -/
def clears (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ face i) ∧ step share face cash floor p = p

theorem receipts_mono (hs : ∀ j i, 0 ≤ share j i) : Monotone (receipts share) := by
  intro p q h i
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hs j i)

theorem step_mono (hs : ∀ j i, 0 ≤ share j i) :
    Monotone (step share face cash floor) := by
  intro p q h i
  exact min_le_min_left _ (max_le_max_left _
    (add_le_add_right (receipts_mono share hs h i) _))

/-- Least and greatest clearing vectors exist without requiring outside creditors. -/
theorem extremal (hs : ∀ j i, 0 ≤ share j i) (hf : ∀ i, 0 ≤ face i)
    (hg : ∀ i, 0 ≤ floor i) :
    ∃ l u, clears share face cash floor l ∧ clears share face cash floor u ∧
      ∀ p, clears share face cash floor p → l ≤ p ∧ p ≤ u := by
  let _ : ∀ i, Fact ((0 : ℝ) ≤ face i) := fun i => ⟨hf i⟩
  let Box := ∀ i, Set.Icc (0 : ℝ) (face i)
  let val : Box → I → ℝ := fun p i => (p i).val
  let F : Box →o Box :=
    { toFun := fun p i => ⟨step share face cash floor (val p) i,
        le_min (hf i) ((hg i).trans (le_max_left _ _)), min_le_left _ _⟩
      monotone' := fun _ _ h i => step_mono share face cash floor hs
        (show val _ ≤ val _ from fun j => h j) i }
  have fixed (x : Box) (hx : F x = x) : clears share face cash floor (val x) :=
    ⟨fun i => (x i).property, congrArg val hx⟩
  refine ⟨val F.lfp, val F.gfp, fixed _ F.map_lfp, fixed _ F.map_gfp, ?_⟩
  intro p hp
  let y : Box := fun i => ⟨p i, hp.1 i⟩
  have hy : F y = y := funext fun i => Subtype.ext (congrFun hp.2 i)
  exact ⟨fun i => F.lfp_le hy.le i, fun i => F.le_gfp hy.ge i⟩

/-- Positive repayment increments, with decreases discarded. -/
def excess (p q : I → ℝ) (i : I) := max 0 (q i - p i)

theorem receipts_change (hs : ∀ j i, 0 ≤ share j i) (p q : I → ℝ) (i : I) :
    receipts share q i - receipts share p i ≤ receipts share (excess p q) i := by
  unfold receipts
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hs j i)

/-- Total inflow increments are the repayment increments weighted by inside shares. -/
theorem total_receipts (z : I → ℝ) :
    ∑ i, receipts share z i = ∑ j, (∑ i, share j i) * z j := by
  unfold receipts
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- With a positive outside share at every bank, positive increments cannot
be financed entirely by incremental interbank receipts. -/
theorem no_recycling (outside : ∀ j, ∑ i, share j i < 1) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (h : ∑ i, z i ≤ ∑ i, receipts share z i) : ∀ i, z i = 0 := by
  rw [total_receipts] at h
  intro i
  by_contra ne
  have lt : ∑ j, (∑ k, share j k) * z j < ∑ j, z j := by
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_of_le_one_left (hz j) (outside j).le
    · exact ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_left (lt_of_le_of_ne (hz i) (Ne.symm ne))
        (outside i)⟩
  exact h.not_gt lt

/-- Strict outside shares make clearing unique, also for a fixed guarantee. -/
theorem unique (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    {p q : I → ℝ} (hp : clears share face cash floor p)
    (hq : clears share face cash floor q) : p = q := by
  have compare (a b : I → ℝ) (ha : clears share face cash floor a)
      (hb : clears share face cash floor b) : b ≤ a := by
    have bound (i : I) : excess a b i ≤ receipts share (excess a b) i := by
      have h₁ := congrFun ha.2 i
      have h₂ := congrFun hb.2 i
      have h₃ := receipts_change share hs a b i
      have hz : 0 ≤ receipts share (excess a b) i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) (le_max_left _ _)
      change max 0 (b i - a i) ≤ receipts share (excess a b) i
      unfold step at h₁ h₂
      grind
    have zero := no_recycling share outside (excess a b) (fun _ => le_max_left _ _)
      (Finset.sum_le_sum fun i _ => bound i)
    intro i
    exact sub_nonpos.mp ((le_max_right _ _).trans (zero i).le)
  exact le_antisymm (compare q p hq hp) (compare p q hp hq)

/-- A closed two-bank cycle can clear at every common payment between zero and face. -/
theorem closed_cycle (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clears (fun i j : Bool => if i = j then 0 else 1) (fun _ => 1) 0 0 (fun _ => t) := by
  refine ⟨fun _ => ht, funext fun i => ?_⟩
  cases i <;> simp [step, receipts, max_eq_right ht.1, min_eq_right ht.2]

/-- Bank true owes four, half to bank false. Losing two units of external cash
causes the creditor to default on one unit of its own two-unit debt. -/
theorem two_bank_shock :
    let w := fun j i : Bool => if j && !i then (1 : ℝ) / 2 else 0
    let d := fun i : Bool => if i then (4 : ℝ) else 2
    clears w d (fun i => if i then 4 else 0) 0 d ∧
    clears w d (fun i => if i then 2 else 0) 0 (fun i => if i then 2 else 1) := by
  intro w d
  constructor <;> constructor
  · intro i
    cases i <;> norm_num [d]
  · funext i
    cases i <;> norm_num [step, receipts, d, w, min_def, max_def]
  · intro i
    cases i <;> norm_num [d]
  · funext i
    cases i <;> norm_num [step, receipts, d, w, min_def, max_def]

end MathEconLib.Examples.Choice.InterbankClearing
