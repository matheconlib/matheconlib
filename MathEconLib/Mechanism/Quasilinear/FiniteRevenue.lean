/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite quasilinear revenue certificates

A supplied nonnegative flow weights truthful incentive and zero-utility participation constraints.
Flow goes from a true type toward a deviation report, or to exit. Its outgoing mass equals the
type's probability mass plus incoming mass. Payments are paid by the buyer.

The revenue identity retains weighted IC and participation slacks. Probability-weighted virtual
values do not divide by type masses: zero-mass reports can still contribute through incoming flow.
The identity is algebraic; bounds require pointwise IC and participation, including null types.
Equality with allocated virtual surplus requires the positively weighted constraints to bind.
Equality with its allocation-maximized bound additionally requires virtual-maximizing support.

## References

Yang Cai, Nikhil R. Devanur and S. Matthew Weinberg (2018), *A Duality-Based Unified Approach to
Bayesian Mechanism Design*, Section 3.1. [arXiv:1812.01577](https://arxiv.org/abs/1812.01577).
This is the finite one-buyer supplied-flow calculation, not optimal-flow construction, strong
duality, or a multiple-bidder integration theorem.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.Mechanism.Quasilinear.FiniteRevenue

variable {T O : Type*} [Fintype T] [Fintype O]

/-- A nonnegative flow on true-type-to-report IC constraints and true-type-to-exit constraints.
The flow is not a probability transition kernel. -/
structure IsRevenueFlow (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ) : Prop where
  nonneg : ∀ t s, 0 ≤ flow t s
  exit_nonneg : ∀ t, 0 ≤ exitFlow t
  balance : ∀ t, (∑ s, flow t s) + exitFlow t = d.pmf t + ∑ s, flow s t

/-- Truthful utility relative to the explicitly available zero-utility exit. -/
noncomputable def truthfulUtility (value : T → O → ℝ) (allocation : T → FinDist O)
    (payment : T → ℝ) (t : T) : ℝ :=
  (allocation t).expect (value t) - payment t

/-- Truthful IC slack against another report, with the true valuation held fixed. -/
noncomputable def icSlack (value : T → O → ℝ) (allocation : T → FinDist O)
    (payment : T → ℝ) (t s : T) : ℝ :=
  truthfulUtility value allocation payment t -
    ((allocation s).expect (value t) - payment s)

/-- Virtual valuation already weighted by probability mass. Incoming IC flow changes it even at
a zero-mass report. -/
def weightedVirtualValue (d : FinDist T) (flow : T → T → ℝ) (value : T → O → ℝ)
    (t : T) (o : O) : ℝ :=
  d.pmf t * value t o + ∑ s, flow s t * (value t o - value s o)

/-- The outer sum is unweighted: type probability is already included in the virtual value. -/
noncomputable def weightedVirtualSurplus (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (allocation : T → FinDist O) : ℝ :=
  ∑ t, (allocation t).expect (weightedVirtualValue d flow value t)

private theorem expect_weightedVirtualValue (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (allocation : T → FinDist O) (t : T) :
    (allocation t).expect (weightedVirtualValue d flow value t) =
      d.pmf t * (allocation t).expect (value t) +
        ∑ s, flow s t * ((allocation t).expect (value t) - (allocation t).expect (value s)) := by
  simp only [weightedVirtualValue, FinDist.expect_eq_sum, smul_eq_mul, mul_add, mul_sub,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_left_comm]
  rw [Finset.sum_comm (f := fun o s ↦ flow s t * ((allocation t).pmf o * value t o)),
    Finset.sum_comm (f := fun o s ↦ flow s t * ((allocation t).pmf o * value s o))]

/-- The exact finite revenue identity. Only conservation is needed here; nonnegative flows and
incentive/participation slacks are needed for its upper-bound corollaries. -/
theorem revenue_eq_weightedVirtualSurplus_sub_slacks (d : FinDist T)
    (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (balance : ∀ t, (∑ s, flow t s) + exitFlow t = d.pmf t + ∑ s, flow s t)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ) :
    d.expect payment = weightedVirtualSurplus d flow value allocation -
      (∑ t, ∑ s, flow t s * icSlack value allocation payment t s) -
      ∑ t, exitFlow t * truthfulUtility value allocation payment t := by
  classical
  simp only [weightedVirtualSurplus, expect_weightedVirtualValue, icSlack, truthfulUtility]
  have he : ∀ t, exitFlow t = d.pmf t + (∑ s, flow s t) - ∑ s, flow t s :=
    fun t ↦ by linarith [balance t]
  change (∑ t, d.pmf t * payment t) = _
  simp only [he, mul_sub, sub_mul, add_mul, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun t s ↦ flow s t * (allocation t).expect (value s)),
    Finset.sum_comm (f := fun t s ↦ flow s t * payment t)]
  ring

/-- Pointwise IC and participation give the allocated-virtual-surplus upper bound. -/
theorem revenue_le_weightedVirtualSurplus (d : FinDist T) (flow : T → T → ℝ)
    (exitFlow : T → ℝ) (hflow : IsRevenueFlow d flow exitFlow)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    d.expect payment ≤ weightedVirtualSurplus d flow value allocation :=
  calc
    d.expect payment = _ :=
      revenue_eq_weightedVirtualSurplus_sub_slacks d flow exitFlow hflow.balance
        value allocation payment
    _ ≤ weightedVirtualSurplus d flow value allocation -
        ∑ t, ∑ s, flow t s * icSlack value allocation payment t s :=
      sub_le_self _ (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hflow.exit_nonneg t) (hIR t))
    _ ≤ weightedVirtualSurplus d flow value allocation :=
      sub_le_self _ (Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (hflow.nonneg t s) (hIC t s))

private theorem sum_mul_eq_zero_iff {A : Type*} [Fintype A] (w z : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, 0 ≤ z a) :
    (∑ a, w a * z a) = 0 ↔ ∀ a, 0 < w a → z a = 0 :=
  ⟨fun h a ha ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ mul_nonneg (hw a) (hz a))).mp h a (Finset.mem_univ a))).resolve_left ha.ne',
    fun h ↦ Finset.sum_eq_zero fun a _ ↦ mul_eq_zero.mpr
      ((eq_or_lt_of_le (hw a)).elim (fun e ↦ Or.inl e.symm) (fun hp ↦ Or.inr (h a hp)))⟩

/-- Equality requires exactly the positively weighted IC and exit constraints to bind. -/
theorem revenue_eq_weightedVirtualSurplus_iff_binding (d : FinDist T)
    (flow : T → T → ℝ) (exitFlow : T → ℝ) (hflow : IsRevenueFlow d flow exitFlow)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    d.expect payment = weightedVirtualSurplus d flow value allocation ↔
      (∀ t s, 0 < flow t s → icSlack value allocation payment t s = 0) ∧
        ∀ t, 0 < exitFlow t → truthfulUtility value allocation payment t = 0 := by
  rw [revenue_eq_weightedVirtualSurplus_sub_slacks d flow exitFlow hflow.balance
    value allocation payment]
  rw [sub_sub, sub_eq_self]
  rw [add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hflow.nonneg t s) (hIC t s))
    (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hflow.exit_nonneg t) (hIR t))]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (hflow.nonneg t s) (hIC t s))]
  simpa only [Finset.mem_univ, forall_const] using
    and_congr
      (forall_congr' fun t ↦ sum_mul_eq_zero_iff (flow t)
        (icSlack value allocation payment t) (hflow.nonneg t) (hIC t))
      (sum_mul_eq_zero_iff exitFlow (truthfulUtility value allocation payment)
        hflow.exit_nonneg hIR)

/-- A supplied pointwise virtual-value bound also bounds the lottery's virtual surplus. -/
theorem weightedVirtualSurplus_le_sum_bound (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (allocation : T → FinDist O) (bound : T → ℝ)
    (hbound : ∀ t o, weightedVirtualValue d flow value t o ≤ bound t) :
    weightedVirtualSurplus d flow value allocation ≤ ∑ t, bound t :=
  Finset.sum_le_sum fun t _ ↦
    (FinDist.expect_mono (allocation t) _ (fun _ ↦ bound t) (hbound t)).trans_eq
      (FinDist.expect_const (allocation t) (bound t))

/-- A supplied feasible-outcome bound gives a revenue certificate for every IC, participating menu.
No optimization of the flow is asserted. -/
theorem revenue_le_sum_bound (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (hflow : IsRevenueFlow d flow exitFlow) (value : T → O → ℝ)
    (allocation : T → FinDist O) (payment bound : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t)
    (hbound : ∀ t o, weightedVirtualValue d flow value t o ≤ bound t) :
    d.expect payment ≤ ∑ t, bound t :=
  (revenue_le_weightedVirtualSurplus d flow exitFlow hflow value allocation payment hIC hIR).trans
    (weightedVirtualSurplus_le_sum_bound d flow value allocation bound hbound)

/-- The highest virtual value among the finite carrier of feasible pure outcomes. -/
noncomputable def virtualMax [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (t : T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (weightedVirtualValue d flow value t)

/-- Each feasible pure outcome is bounded by the finite virtual maximum. -/
theorem le_virtualMax [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (t : T) (o : O) :
    weightedVirtualValue d flow value t o ≤ virtualMax d flow value t :=
  Finset.le_sup' _ (Finset.mem_univ o)

private theorem expect_le_virtualMax [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (allocation : T → FinDist O) (t : T) :
    (allocation t).expect (weightedVirtualValue d flow value t) ≤ virtualMax d flow value t :=
  (FinDist.expect_mono (allocation t) _ (fun _ ↦ virtualMax d flow value t)
    (le_virtualMax d flow value t)).trans_eq
      (FinDist.expect_const (allocation t) (virtualMax d flow value t))

private theorem expect_eq_virtualMax_iff [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (value : T → O → ℝ) (allocation : T → FinDist O) (t : T) :
    (allocation t).expect (weightedVirtualValue d flow value t) = virtualMax d flow value t ↔
      ∀ o, 0 < (allocation t).pmf o →
        weightedVirtualValue d flow value t o = virtualMax d flow value t :=
  ⟨fun h o ho ↦
    (FinDist.eq_expect_of_pmf_pos_of_forall_le_expect
      (fun b ↦ (le_virtualMax d flow value t b).trans_eq h.symm) ho).trans h,
    fun h ↦ calc
      (allocation t).expect (weightedVirtualValue d flow value t) =
          (allocation t).expect (fun _ ↦ virtualMax d flow value t) :=
        Finset.sum_congr rfl fun o _ ↦
          (eq_or_lt_of_le ((allocation t).nonneg o)).elim
            (fun hz ↦ by simp only [← hz, zero_smul])
            (fun hp ↦ congrArg (fun z : ℝ ↦ (allocation t).pmf o • z) (h o hp))
      _ = virtualMax d flow value t := FinDist.expect_const _ _⟩

/-- Virtual surplus attains its feasible maximum exactly when every report's lottery is supported
on maximizers. Zero-mass reports remain because their weighted virtual values can be nonzero. -/
theorem weightedVirtualSurplus_eq_sum_virtualMax_iff [Nonempty O]
    (d : FinDist T) (flow : T → T → ℝ) (value : T → O → ℝ)
    (allocation : T → FinDist O) :
    weightedVirtualSurplus d flow value allocation = (∑ t, virtualMax d flow value t) ↔
      ∀ t o, 0 < (allocation t).pmf o →
        weightedVirtualValue d flow value t o = virtualMax d flow value t := by
  change (∑ t, (allocation t).expect (weightedVirtualValue d flow value t)) = _ ↔ _
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ ↦ sub_nonneg.mpr (expect_le_virtualMax d flow value allocation t)),
    Finset.mem_univ, forall_const, sub_eq_zero]
  exact forall_congr' fun t ↦ eq_comm.trans (expect_eq_virtualMax_iff d flow value allocation t)

/-- Maximizing over feasible outcomes gives a bound independent of the selected allocation. -/
theorem revenue_le_sum_virtualMax [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (exitFlow : T → ℝ) (hflow : IsRevenueFlow d flow exitFlow)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    d.expect payment ≤ ∑ t, virtualMax d flow value t :=
  revenue_le_sum_bound d flow exitFlow hflow value allocation payment
    (virtualMax d flow value) hIC hIR (le_virtualMax d flow value)

/-- A revenue-optimality certificate additionally requires virtual-maximizing support, not only
binding weighted IC/participation constraints. The claim is conditional on the supplied flow. -/
theorem revenue_eq_sum_virtualMax_iff [Nonempty O] (d : FinDist T) (flow : T → T → ℝ)
    (exitFlow : T → ℝ) (hflow : IsRevenueFlow d flow exitFlow)
    (value : T → O → ℝ) (allocation : T → FinDist O) (payment : T → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) :
    d.expect payment = (∑ t, virtualMax d flow value t) ↔
      ((∀ t s, 0 < flow t s → icSlack value allocation payment t s = 0) ∧
        ∀ t, 0 < exitFlow t → truthfulUtility value allocation payment t = 0) ∧
      ∀ t o, 0 < (allocation t).pmf o →
        weightedVirtualValue d flow value t o = virtualMax d flow value t := by
  have hle := revenue_le_weightedVirtualSurplus d flow exitFlow hflow
    value allocation payment hIC hIR
  have hmax := weightedVirtualSurplus_le_sum_bound d flow value allocation
    (virtualMax d flow value) (le_virtualMax d flow value)
  have hsplit : d.expect payment = (∑ t, virtualMax d flow value t) ↔
      d.expect payment = weightedVirtualSurplus d flow value allocation ∧
        weightedVirtualSurplus d flow value allocation = (∑ t, virtualMax d flow value t) :=
    ⟨fun h ↦ ⟨le_antisymm hle (hmax.trans_eq h.symm), le_antisymm hmax (h ▸ hle)⟩,
      fun h ↦ h.1.trans h.2⟩
  exact hsplit.trans (and_congr
    (revenue_eq_weightedVirtualSurplus_iff_binding d flow exitFlow hflow
      value allocation payment hIC hIR)
    (weightedVirtualSurplus_eq_sum_virtualMax_iff d flow value allocation))

/-- Flow conservation sends exactly total type mass, one, into the exit sink. -/
theorem IsRevenueFlow.sum_exitFlow (d : FinDist T) (flow : T → T → ℝ) (exitFlow : T → ℝ)
    (hflow : IsRevenueFlow d flow exitFlow) : (∑ t, exitFlow t) = 1 := by
  have h := congrArg (fun f : T → ℝ ↦ ∑ t, f t) (funext hflow.balance)
  simp only [Finset.sum_add_distrib, d.sum_one] at h
  linarith [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := flow)]

end MathEconLib.Mechanism.Quasilinear.FiniteRevenue
