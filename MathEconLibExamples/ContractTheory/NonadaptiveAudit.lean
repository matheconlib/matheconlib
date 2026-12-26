/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Map
public import MathEconLibExamples.ContractTheory.HiddenAction

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Sigma

/-!
# Nonadaptive audits as finite hidden-action contracts

A risk-neutral agent chooses an effort subset before learning the audit set. A fixed lottery
chooses the audit set independently of effort. Conditional on the set and effort, the audited
tasks have independent binary outcomes. Wages depend on the observed audit set and success
subset. Every effort subset is a feasible deviation.

The expected payment from `FinDist.finMixture` agrees with the direct sum over audit sets and
success subsets. The full-effort comparison in that formula is equivalent to C3's weak
`EffortIC`. The observation type includes all feasible pairs, including pairs with zero mass,
so pointwise limited liability and caps use the same domain as the audit model. Participation
is a separate check against an outside option.

## References

Yoon-Jong Lee (2026), *Audited Multitask Contracts under Verification Bottlenecks*,
[pinned Lean specification, §1](https://github.com/kpcpark/audited-multitask-contracts/blob/ef202c83e8c3b8ae47ccab0d2db520b0bd482321/AuditedMultitask/Statement.lean#L226).
The finite sums specialize `NonAdaptiveContract.expectedPay`,
`NonAdaptiveContract.ImplementsFullEffort`, and `MultitaskInstance.obsProb` to the feasible
audit family. The lottery carries normalization and feasibility. This example studies the
agent's response to a fixed policy and wage; optimization and adaptive audits are separate.
-/

public noncomputable section

open MathEconLib.ContractTheory.HiddenAction MathEconLib.Probability

namespace MathEconLibExamples.ContractTheory.NonadaptiveAudit

variable {Task : Type*} [DecidableEq Task]

/-- A feasible audit set together with the subset of audited tasks that succeed. -/
abbrev Observation (F : Finset (Finset Task)) := (A : ↥F) × ↥A.val.powerset

private def profileEquiv (A : Finset Task) : (A → Bool) ≃ ↥A.powerset where
  toFun b :=
    ⟨A.filter (fun i ↦ ∃ h : i ∈ A, b ⟨i, h⟩ = true),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  invFun Y i := decide (i.val ∈ Y.val)
  left_inv b := by
    funext i
    have hi := i.property
    change decide (i.val ∈ A.filter _) = b i
    simp [hi]
  right_inv Y := by
    apply Subtype.ext
    ext i
    change i ∈ A.filter _ ↔ i ∈ Y.val
    simp only [Finset.mem_filter, decide_eq_true_eq]
    refine ⟨fun h ↦ h.2.elim (fun _ hy ↦ hy), fun hy ↦ ?_⟩
    have hi := Finset.mem_powerset.mp Y.property hy
    exact ⟨hi, ⟨hi, hy⟩⟩

variable {F : Finset (Finset Task)}

/-- The task success rate is selected by the agent's effort subset. -/
@[expose] def successRate (p q : Task → unitInterval) (S : Finset Task) (i : Task) : unitInterval :=
  if i ∈ S then p i else q i

/-- Sample an audit set and report its independently generated success subset. -/
def outcomeLaw (policy : FinDist ↥F) (p q : Task → unitInterval) (S : Finset Task) :
    FinDist (Observation F) :=
  policy.finMixture fun A ↦
    FinDist.map
      (FinDist.productD fun i : ↥A.val ↦ HiddenAction.bernoulliBool (successRate p q S i.val))
      (fun b ↦ ⟨A, profileEquiv A.val b⟩)

/-- Direct audit formula for expected transfer, summed over feasible observations. -/
@[expose] def expectedPay (policy : FinDist ↥F) (p q : Task → unitInterval)
    (w : Observation F → ℝ) (S : Finset Task) : ℝ :=
  ∑ A : ↥F, policy.pmf A * ∑ Y : ↥A.val.powerset,
    (∏ i ∈ A.val, if i ∈ Y.val then (successRate p q S i : ℝ)
      else 1 - (successRate p q S i : ℝ)) * w ⟨A, Y⟩

private lemma bernoulli_pmf (r : unitInterval) (b : Bool) :
    (HiddenAction.bernoulliBool r).pmf b = if b then (r : ℝ) else 1 - (r : ℝ) := by
  rw [HiddenAction.bernoulliBool, FinDist.mixture_pmf, FinDist.pure_pmf, FinDist.pure_pmf]
  cases b <;> simp

private lemma expect_auditSet (p q : Task → unitInterval) (w : Observation F → ℝ)
    (S : Finset Task) (A : ↥F) :
    (FinDist.map
      (FinDist.productD fun i : ↥A.val ↦ HiddenAction.bernoulliBool (successRate p q S i.val))
      (fun b ↦ (⟨A, profileEquiv A.val b⟩ : Observation F))).expect w =
    ∑ Y : ↥A.val.powerset,
      (∏ i ∈ A.val, if i ∈ Y.val then (successRate p q S i : ℝ)
        else 1 - (successRate p q S i : ℝ)) * w ⟨A, Y⟩ := by
  rw [FinDist.expect_map, FinDist.expect_eq_sum]
  refine Fintype.sum_equiv (profileEquiv A.val) _ _ fun b ↦ ?_
  simp only [FinDist.productD_pmf, bernoulli_pmf, smul_eq_mul, Function.comp_apply]
  congr 1
  rw [← Finset.prod_coe_sort A.val]
  apply Finset.prod_congr rfl
  intro i _
  have hb : decide (i.val ∈ (profileEquiv A.val b).val) = b i :=
    congrFun ((profileEquiv A.val).left_inv b) i
  simp only [← hb, decide_eq_true_eq]

/-- The hidden-action row and the direct audit formula give the same pay at every effort. -/
theorem expect_outcomeLaw (policy : FinDist ↥F) (p q : Task → unitInterval)
    (w : Observation F → ℝ) (S : Finset Task) :
    (outcomeLaw policy p q S).expect w = expectedPay policy p q w S := by
  simp only [outcomeLaw, FinDist.expect_finMixture, FinDist.expect_eq_sum policy,
    smul_eq_mul, expect_auditSet, expectedPay]

/-- Additive effort cost for the subset of tasks on which effort is exerted. -/
@[expose] def effortCost (cost : Task → ℝ) (S : Finset Task) : ℝ := ∑ i ∈ S, cost i

/-- Full effort is weakly incentive compatible exactly when the drop in expected pay for
every deviation covers the cost saved by shirking. -/
theorem effortIC_full_iff [Fintype Task] (policy : FinDist ↥F) (p q : Task → unitInterval)
    (cost : Task → ℝ) (w : Observation F → ℝ) :
    EffortIC (outcomeLaw policy p q) id (effortCost cost) w Finset.univ ↔
      ∀ S : Finset Task, (∑ i ∈ Finset.univ \ S, cost i) ≤
        expectedPay policy p q w Finset.univ - expectedPay policy p q w S := by
  simp only [effortIC_iff, agentUtility, Function.id_comp, expect_outcomeLaw, effortCost]
  refine forall_congr' fun S ↦ ?_
  have hc := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := cost)
  constructor <;> intro h <;> linarith

/-! ## Two labeled tasks with a fair single-task audit -/

/-- The empty audit and each of the two singleton audits are feasible. -/
def twoTaskFamily : Finset (Finset (Fin 2)) := {∅, {0}, {1}}

private def singleTaskAudit (i : Fin 2) : ↥twoTaskFamily :=
  ⟨{i}, by fin_cases i <;> simp [twoTaskFamily]⟩

/-- Audit one of the two tasks with equal probability. -/
def twoTaskPolicy : FinDist ↥twoTaskFamily :=
  FinDist.mixture HiddenAction.half (FinDist.pure (singleTaskAudit 0))
    (FinDist.pure (singleTaskAudit 1))

private def successBonus (Y : Finset (Fin 2)) : ℝ :=
  if 0 ∈ Y then 2 else if 1 ∈ Y then 1 else 0

/-- A success on task 0 pays two and a success on task 1 pays one. -/
def twoTaskWage (o : Observation twoTaskFamily) : ℝ := successBonus o.2.val

private lemma powerset_singleton (i : Fin 2) : ({i} : Finset (Fin 2)).powerset = {∅, {i}} := by
  rw [← Finset.insert_empty, Finset.powerset_insert]
  simp

private lemma twoTaskPay (S : Finset (Fin 2)) :
    expectedPay twoTaskPolicy (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter)
        twoTaskWage S =
      (successRate (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter) S 0 : ℝ) +
        (successRate (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter) S 1 : ℝ) /
          2 := by
  rw [← expect_outcomeLaw, outcomeLaw, FinDist.expect_finMixture, twoTaskPolicy,
    FinDist.expect_mixture]
  have h (A : ↥twoTaskFamily) := Finset.sum_coe_sort A.val.powerset (fun Y ↦
    (∏ i ∈ A.val, if i ∈ Y then
      (successRate (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter) S i : ℝ)
    else 1 -
      (successRate (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter) S i : ℝ)) *
      successBonus Y)
  simp only [FinDist.expect_pure, expect_auditSet, twoTaskWage, h, singleTaskAudit,
    smul_eq_mul, HiddenAction.half]
  simp [powerset_singleton, successBonus]
  ring

/-- The direct audit formula and the C3 row each give expected pay `9/8` at full effort. -/
theorem twoTaskExpect_full :
    (outcomeLaw twoTaskPolicy (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter)
      Finset.univ).expect twoTaskWage = 9 / 8 := by
  rw [expect_outcomeLaw, twoTaskPay]
  norm_num [successRate, HiddenAction.threeQuarters]

/-- The asymmetric single-task audit supports full effort against every feasible effort subset. -/
theorem twoTaskEffortIC :
    EffortIC
      (outcomeLaw twoTaskPolicy (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter))
      id (effortCost fun _ ↦ 1 / 4) twoTaskWage Finset.univ := by
  apply (effortIC_full_iff _ _ _ _ _).mpr
  intro S
  rw [twoTaskPay, twoTaskPay]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter, Fin.sum_univ_two]
  by_cases h₀ : (0 : Fin 2) ∈ S <;> by_cases h₁ : (1 : Fin 2) ∈ S <;>
    norm_num [successRate, HiddenAction.threeQuarters, HiddenAction.quarter, h₀, h₁]

/-- Full effort meets the explicit outside option at equality and the wages respect the
pointwise interval `[0, 2]` on the entire feasible observation type. -/
theorem twoTaskParticipates_and_bounds :
    Participates
      (outcomeLaw twoTaskPolicy (fun _ ↦ HiddenAction.threeQuarters) (fun _ ↦ HiddenAction.quarter))
      id (effortCost fun _ ↦ 1 / 4) (5 / 8) twoTaskWage Finset.univ ∧
    LimitedLiability twoTaskWage ∧ TransferCap 2 twoTaskWage := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Participates, agentUtility, Function.id_comp, twoTaskExpect_full,
      effortCost, Fin.sum_univ_two]
    norm_num
  · intro o
    simp only [twoTaskWage, successBonus]
    split_ifs <;> norm_num
  · intro o
    simp only [twoTaskWage, successBonus]
    split_ifs <;> norm_num

end MathEconLibExamples.ContractTheory.NonadaptiveAudit
