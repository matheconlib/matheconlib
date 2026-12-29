/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recurring fees and the value of changing investment policy

A constant subscription is paid every period, regardless of the chosen
action. Under the invariant law of an old optimal feedback rule, its
break-even rate splits into immediate savings and a nonnegative premium
for allowing strategic changes after adopting the report.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

noncomputable section

variable {X A : Type*} [Fintype X] (M : Model X A) (β : ℝ≥0) (hβ : β < 1)
  (old new : X → A → ℝ)

/-- Present value at each operating state after deducting the optimized bill. -/
def present (bill : X → A → ℝ) (h : β < 1) := valueFunction (net M bill) β h

/-- A state-independent subscription shifts every value by its discounted cost. -/
theorem recurring_shift (fee : ℝ) :
    present M β (fun s a ↦ new s a + fee) hβ =
      fun s ↦ present M β new hβ s - fee / (1 - (β : ℝ)) := by
  let N := net M (fun s a ↦ new s a + fee)
  let v := present M β new hβ
  let t := fee / (1 - (β : ℝ))
  have ht : fee + (β : ℝ) * t = t := by
    have h : (β : ℝ) < 1 := hβ
    unfold t
    field_simp
    ring
  have hs (i a) : score N β (fun s ↦ v s - t) i a =
      score (net M new) β v i a - t := by
    simp only [score, N, net, FinDist.expect_sub, FinDist.expect_const]
    linarith
  symm
  apply (contracts N β hβ).fixedPoint_unique
  change bellman N β (fun s ↦ v s - t) = _
  funext i
  have hv : bellman (net M new) β v i = v i := congrFun (fixed (net M new) β hβ) i
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := attained N β (fun s ↦ v s - t) i
    rw [he, hs]
    exact sub_le_sub ((score_le_bellman (net M new) β v i ha).trans hv.le) le_rfl
  · obtain ⟨a, ha, he⟩ := attained (net M new) β v i
    change v i - t ≤ _
    rw [← hv, he, ← hs]
    exact score_le_bellman N β _ i ha

/-- Exact recurring price ceiling, including indifference. -/
theorem subscription_iff (fee : ℝ) (i : X) :
    present M β old hβ i ≤ present M β (fun s a ↦ new s a + fee) hβ i ↔
      fee ≤ (1 - (β : ℝ)) * (present M β new hβ i - present M β old hβ i) := by
  rw [recurring_shift]
  have h : (β : ℝ) < 1 := hβ
  rw [mul_comm, ← div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro ht <;> linarith

/-- A pointwise fall in attainable bills weakly raises the fixed point.
No mixing hypothesis or stationary distribution is needed. -/
theorem present_mono (hle : ∀ i, ∀ a ∈ M.menu i, new i a ≤ old i a) (i : X) :
    present M β old hβ i ≤ present M β new hβ i := by
  let v := present M β old hβ
  let w := present M β new hβ
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j - w j)
    ⟨i, Finset.mem_univ i⟩
  obtain ⟨a, ha, he⟩ := attained (net M old) β v s
  have ho : v s = score (net M old) β v s a :=
    (congrFun (fixed (net M old) β hβ) s).symm.trans he
  have hn : score (net M new) β w s a ≤ w s :=
    (score_le_bellman (net M new) β w s ha).trans (congrFun (fixed (net M new) β hβ) s).le
  have e := (M.row s a).expect_mono (fun j ↦ v j - w j) (fun _ ↦ v s - w s)
    (fun j ↦ hs j (Finset.mem_univ j))
  rw [FinDist.expect_sub, FinDist.expect_const] at e
  simp only [score, net] at ho hn
  have h : (β : ℝ) < 1 := hβ
  have hmax : v s - w s ≤ 0 := by
    by_contra! hp
    linarith only [ho, hn, hle s a ha, mul_le_mul_of_nonneg_left e β.coe_nonneg,
      mul_lt_mul_of_pos_right h hp]
  exact sub_nonpos.mp ((hs i (Finset.mem_univ i)).trans hmax)

variable (π : X → A) (μ : FinDist X)

/-- On the old optimal policy's invariant law, annualized willingness
to pay equals direct savings plus the new opportunity cost of keeping
the old actions. The law need not be invariant for the new policy. -/
theorem stationary_split
    (hμ : FinDist.finMixture μ (fun i ↦ M.row i (π i)) = μ)
    (ho : ∀ i, score (net M old) β (present M β old hβ) i (π i) = present M β old hβ i) :
    (1 - (β : ℝ)) * (μ.expect (present M β new hβ) - μ.expect (present M β old hβ)) =
      μ.expect (fun i ↦ old i (π i) - new i (π i)) +
        μ.expect (fun i ↦ shortfall M β new (present M β new hβ) i (π i)) := by
  let v := present M β old hβ
  let w := present M β new hβ
  let P := fun i ↦ M.row i (π i)
  let D := fun i ↦ w i - v i
  let g := fun i ↦ old i (π i) - new i (π i)
  let r := fun i ↦ shortfall M β new w i (π i)
  have step : g + r = fun i ↦ D i - ((β : ℝ) • (fun j ↦ (P j).expect D)) i := by
    funext i
    have hw : bellman (net M new) β w i = w i := congrFun (fixed (net M new) β hβ) i
    have hv : score (net M old) β v i (π i) = v i := ho i
    simp only [Pi.add_apply, g, r, shortfall, hw, D, Pi.smul_apply, smul_eq_mul,
      P, FinDist.expect_sub]
    simp only [score, net] at hv ⊢
    linarith
  have hs : μ.expect (fun i ↦ (P i).expect D) = μ.expect D := by
    rw [← FinDist.expect_finMixture]
    exact congrArg (fun p : FinDist X ↦ p.expect D) hμ
  change (1 - (β : ℝ)) * (μ.expect w - μ.expect v) = μ.expect g + μ.expect r
  rw [← FinDist.expect_add, step, FinDist.expect_sub, FinDist.expect_smul, hs]
  unfold D
  rw [FinDist.expect_sub, smul_eq_mul]
  ring

/-- Keeping the incumbent actions yields a lower bound on the annualized
value of reoptimization. -/
theorem stationary_floor
    (hμ : FinDist.finMixture μ (fun i ↦ M.row i (π i)) = μ)
    (ha : ∀ i, π i ∈ M.menu i)
    (ho : ∀ i, score (net M old) β (present M β old hβ) i (π i) = present M β old hβ i) :
    μ.expect (fun i ↦ old i (π i) - new i (π i)) ≤
      (1 - (β : ℝ)) * (μ.expect (present M β new hβ) - μ.expect (present M β old hβ)) := by
  rw [stationary_split M β hβ old new π μ hμ ho]
  exact le_add_of_nonneg_right (μ.expect_nonneg _ fun i ↦
    sub_nonneg.mpr (score_le_bellman (net M new) β _ i (ha i)))

end

end MathEconLibExamples.Recovery
