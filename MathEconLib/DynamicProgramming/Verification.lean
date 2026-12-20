/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Lifetime-payoff verification for finite deterministic decision problems

A deterministic plan lists one action for each period from a given initial state. Its
actions must be available at the states reached by that plan. For a nonnegative discount
strictly below one, the Bellman fixed point bounds the payoff of every feasible plan.
A feasible greedy stationary policy attains this value from every initial state.

Daniel Lyng's Econlib provides the formalization antecedent for
[plan payoffs and verification](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Optimization/DynamicProgramming/Core/Optimality.lean)
(`stateSeq`, `isFeasible`, `value_ge_payoff`, and `stationary_plan_payoff_eq`).
Here finite states and finite feasible menus bound rewards along feasible paths, and
one discounted gap identity handles both domination and equality.

* Richard Bellman (1957), *Dynamic Programming*, Princeton University Press.
  <https://press.princeton.edu/books/paperback/9780691146683/dynamic-programming>.
* David Blackwell (1965), *Discounted Dynamic Programming*, Annals of Mathematical
  Statistics 36(1), 226–235. <https://doi.org/10.1214/aoms/1177700285>.
-/

@[expose] public section

open Filter Function NNReal
open scoped Topology

namespace MathEconLib.DynamicProgramming.FiniteDecisionProblem

variable {S A : Type*} (D : FiniteDecisionProblem S A)

/-- State reached in each period from initial state `s₀` under the action sequence `π`. -/
def planState (D : FiniteDecisionProblem S A) (s₀ : S) (π : ℕ → A) : ℕ → S
  | 0 => s₀
  | n + 1 => D.transition (planState D s₀ π n) (π n)

/-- Each action of the plan belongs to the menu at its realized state. -/
def IsFeasiblePlan (s₀ : S) (π : ℕ → A) : Prop :=
  ∀ n, π n ∈ D.feasible (D.planState s₀ π n)

/-- Discounted sum of rewards along a deterministic plan. It represents lifetime
payoff on the domain where the discounted reward series is summable. -/
noncomputable def discountedPayoff (β : ℝ≥0) (s₀ : S) (π : ℕ → A) : ℝ :=
  ∑' n, (β : ℝ) ^ n * D.reward (D.planState s₀ π n) (π n)

/-- Action sequence induced from `s₀` by a stationary rule `σ`. -/
def stationaryPlan (σ : S → A) (s₀ : S) : ℕ → A :=
  fun n ↦ σ ((fun s ↦ D.transition s (σ s))^[n] s₀)

theorem planState_stationaryPlan (σ : S → A) (s₀ : S) (n : ℕ) :
    D.planState s₀ (D.stationaryPlan σ s₀) n = (fun s ↦ D.transition s (σ s))^[n] s₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planState, ih, iterate_succ_apply', stationaryPlan]

theorem isFeasiblePlan_stationaryPlan {σ : S → A} (hσ : ∀ s, σ s ∈ D.feasible s) (s₀ : S) :
    D.IsFeasiblePlan s₀ (D.stationaryPlan σ s₀) := by
  intro n
  rw [planState_stationaryPlan]
  exact hσ _

/-- Feasible plans on finite states have absolutely summable discounted rewards. -/
theorem summable_discountedReward [Finite S] (β : ℝ≥0) (hβ : β < 1) {s₀ : S} {π : ℕ → A}
    (hπ : D.IsFeasiblePlan s₀ π) :
    Summable (fun n ↦ (β : ℝ) ^ n * D.reward (D.planState s₀ π n) (π n)) := by
  classical
  let := Fintype.ofFinite S
  let C := ∑ s : S, ∑ a ∈ D.feasible s, ‖D.reward s a‖
  have hbound (s : S) (a : A) (ha : a ∈ D.feasible s) : ‖D.reward s a‖ ≤ C :=
    (Finset.single_le_sum (fun b _ ↦ norm_nonneg (D.reward s b)) ha).trans
      (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (D.reward x b))
        (Finset.mem_univ s))
  apply ((summable_geometric_of_lt_one β.coe_nonneg hβ).mul_right C).of_norm_bounded
  intro n
  have hn := pow_nonneg β.coe_nonneg n
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn] using
    mul_le_mul_of_nonneg_left (hbound _ _ (hπ n)) hn

private theorem sum_discountedGap (β : ℝ) (u r : ℕ → ℝ) (n : ℕ) :
    (∑ t ∈ Finset.range n, β ^ t * (u t - (r t + β * u (t + 1)))) =
      u 0 - β ^ n * u n - ∑ t ∈ Finset.range n, β ^ t * r t := by
  calc
    _ = ∑ t ∈ Finset.range n, (β ^ t * u t - β ^ (t + 1) * u (t + 1) - β ^ t * r t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_range_sub']; simp

private theorem tendsto_sum_discountedGap [Finite S] (β : ℝ≥0) (hβ : β < 1)
    {s₀ : S} {π : ℕ → A}
    (hπ : D.IsFeasiblePlan s₀ π) (v : S → ℝ) :
    Tendsto (fun n ↦ ∑ t ∈ Finset.range n, (β : ℝ) ^ t *
      (v (D.planState s₀ π t) - D.objective β v (D.planState s₀ π t) (π t)))
      atTop (𝓝 (v s₀ - D.discountedPayoff β s₀ π)) := by
  let := Fintype.ofFinite S
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one β.coe_nonneg (show (β : ℝ) < 1 from hβ)
  have ht : Tendsto (fun n ↦ (β : ℝ) ^ n * v (D.planState s₀ π n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ (β : ℝ) ^ n * ‖v‖) (fun n ↦ ?_) ?_
    · have hn := pow_nonneg β.coe_nonneg n
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn] using
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v (D.planState s₀ π n)) hn
    · simpa only [zero_mul] using hp.mul_const ‖v‖
  have hr := (D.summable_discountedReward β hβ hπ).hasSum.tendsto_sum_nat
  have he (n : ℕ) :
      (∑ t ∈ Finset.range n, (β : ℝ) ^ t *
        (v (D.planState s₀ π t) - D.objective β v (D.planState s₀ π t) (π t))) =
      v s₀ - (β : ℝ) ^ n * v (D.planState s₀ π n) -
        ∑ t ∈ Finset.range n, (β : ℝ) ^ t * D.reward (D.planState s₀ π t) (π t) :=
    sum_discountedGap β (fun t ↦ v (D.planState s₀ π t))
      (fun t ↦ D.reward (D.planState s₀ π t) (π t)) n
  simpa only [he, sub_zero, discountedPayoff] using (tendsto_const_nhds.sub ht).sub hr

variable [Fintype S]

/-- The discounted payoff of every feasible deterministic plan is bounded above by the
Bellman fixed point at its starting state. -/
theorem discountedPayoff_le_valueFunction (β : ℝ≥0) (hβ : β < 1) {s₀ : S} {π : ℕ → A}
    (hπ : D.IsFeasiblePlan s₀ π) :
    D.discountedPayoff β s₀ π ≤ D.valueFunction β hβ s₀ := by
  apply sub_nonneg.mp
  apply ge_of_tendsto' (D.tendsto_sum_discountedGap β hβ hπ _)
  intro n
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg β.coe_nonneg t) (sub_nonneg.mpr ?_)
  simpa only [D.bellman_valueFunction β hβ] using
    D.objective_le_bellman β (D.valueFunction β hβ) _ (hπ t)

/-- A stationary policy choosing a feasible Bellman maximizer in each state attains
the value from every starting state. -/
theorem discountedPayoff_stationaryPlan_eq_valueFunction (β : ℝ≥0) (hβ : β < 1)
    {σ : S → A} (hσ : ∀ s, σ s ∈ D.feasible s)
    (hgreedy : ∀ s, D.valueFunction β hβ s = D.objective β (D.valueFunction β hβ) s (σ s))
    (s₀ : S) :
    D.discountedPayoff β s₀ (D.stationaryPlan σ s₀) = D.valueFunction β hβ s₀ := by
  have hlim := D.tendsto_sum_discountedGap β hβ (D.isFeasiblePlan_stationaryPlan hσ s₀)
    (D.valueFunction β hβ)
  have hgap (t : ℕ) :
      D.valueFunction β hβ (D.planState s₀ (D.stationaryPlan σ s₀) t) -
        D.objective β (D.valueFunction β hβ) (D.planState s₀ (D.stationaryPlan σ s₀) t)
          (D.stationaryPlan σ s₀ t) = 0 := by
    rw [planState_stationaryPlan, stationaryPlan, sub_eq_zero]
    exact hgreedy _
  simp only [hgap, mul_zero, Finset.sum_const_zero] at hlim
  exact (sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)).symm

/-- One feasible stationary policy attains the Bellman value from all initial states. -/
theorem exists_stationaryPlan_attains (β : ℝ≥0) (hβ : β < 1) :
    ∃ σ : S → A, (∀ s, σ s ∈ D.feasible s) ∧
      ∀ s, D.discountedPayoff β s (D.stationaryPlan σ s) = D.valueFunction β hβ s := by
  have h (s : S) : ∃ a ∈ D.feasible s,
      D.valueFunction β hβ s = D.objective β (D.valueFunction β hβ) s a := by
    simpa only [D.bellman_valueFunction β hβ] using D.exists_bellman_eq β (D.valueFunction β hβ) s
  choose σ hf hg using h
  exact ⟨σ, hf, D.discountedPayoff_stationaryPlan_eq_valueFunction β hβ hf hg⟩

/-- The Bellman value is the greatest element of the set of feasible lifetime payoffs. -/
theorem isGreatest_discountedPayoff (β : ℝ≥0) (hβ : β < 1) (s₀ : S) :
    IsGreatest {p : ℝ | ∃ π : ℕ → A, D.IsFeasiblePlan s₀ π ∧ D.discountedPayoff β s₀ π = p}
      (D.valueFunction β hβ s₀) := by
  obtain ⟨σ, hf, he⟩ := D.exists_stationaryPlan_attains β hβ
  refine ⟨⟨D.stationaryPlan σ s₀, D.isFeasiblePlan_stationaryPlan hf s₀, he s₀⟩, ?_⟩
  rintro p ⟨π, hπ, rfl⟩
  exact D.discountedPayoff_le_valueFunction β hβ hπ

end MathEconLib.DynamicProgramming.FiniteDecisionProblem
