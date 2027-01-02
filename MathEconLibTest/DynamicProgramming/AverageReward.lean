/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.AverageReward
public import MathEconLibExamples.DynamicProgramming.Harvest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Average-reward solutions: checked applications

The harvest asset from `MathEconLibExamples.DynamicProgramming.Harvest` at unit discount
has bias `2` in the productive state, `0` once exhausted, and gain `0`. Its rows meet the
cross-state bound with `k = 1 / 2`, so every average-reward theorem applies.

Two absorbing models with `k = 1` show that the strict bound cannot be dropped: with
different rewards in the two traps there is no solution at all, and with equal rewards
every function is a bias.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Tests.DynamicProgramming.AverageReward

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman
open MathEconLib.DynamicProgramming.StochasticBellman.Harvest NNReal Filter
open scoped Topology

/-! ### The harvest asset at unit discount -/

theorem asset_mixes : RowBound asset (1 / 2) :=
  two_mixes half zeroProb (by norm_num [half, zeroProb])

theorem bias_nonneg (i : Bool) : 0 ≤ bias i := by
  cases i <;> norm_num [bias]

theorem bias_le_two (i : Bool) : bias i ≤ 2 := by
  cases i <;> norm_num [bias]

theorem asset_solution (i : Bool) : bellman asset 1 bias i = bias i + 0 := by
  rw [asset_backup, add_zero]

theorem keep_solution (i : Bool) : policyStep asset 1 keep bias i = bias i + 0 := by
  cases i <;> norm_num [policyStep, asset_score, keep, bias]

/-- Every average-reward solution of the asset model has gain zero. -/
theorem asset_gain {w : Bool → ℝ} {g : ℝ} (hw : ∀ i, bellman asset 1 w i = w i + g) :
    g = 0 :=
  gain_unique asset asset_solution hw

/-- Every average-reward solution is the harvest bias plus a constant. -/
theorem asset_solutions {w : Bool → ℝ} {g : ℝ} (hw : ∀ i, bellman asset 1 w i = w i + g) :
    g = 0 ∧ ∃ c : ℝ, ∀ i, w i = c + bias i :=
  eq_const_add_of_solutions asset (by norm_num) (by norm_num) asset_mixes asset_solution hw

/-- Normalizing the exhausted state to zero picks out the harvest bias and gain zero. -/
theorem asset_normalized (z : (Bool → ℝ) × ℝ) (hz0 : z.1 false = 0)
    (hz : ∀ i, bellman asset 1 z.1 i = z.1 i + z.2) : z = (bias, 0) :=
  (existsUnique_normalized_bias asset false (by norm_num) (by norm_num) asset_mixes).unique
    ⟨hz0, hz⟩ ⟨by norm_num [bias], asset_solution⟩

/-- Over any horizon with zero terminal payoff the asset earns at most `2` in total. -/
theorem asset_total_le (n : ℕ) (s : Bool) : (bellman asset 1)^[n] 0 s ≤ 2 := by
  have h := (iterate_bellman_bounds asset bias 0 asset_solution bias_nonneg bias_le_two n s).2
  simp only [mul_zero, sub_zero, add_zero] at h
  exact h.trans (bias_le_two s)

/-- The optimal long-run average reward of the asset is zero from both states. -/
theorem asset_average (s : Bool) :
    Tendsto (fun n : ℕ => (bellman asset 1)^[n] 0 s / n) atTop (𝓝 0) :=
  tendsto_iterate_bellman_div asset bias 0 asset_solution s

/-- Keeping the asset is average optimal: over every horizon, no stationary rule beats it
by more than the bias range `2`. -/
theorem keep_average_optimal (σ : Bool → Bool) (n : ℕ) (s : Bool) :
    (policyStep asset 1 σ)^[n] 0 s ≤ (policyStep asset 1 keep)^[n] 0 s + 2 := by
  have h := iterate_policyStep_le_of_greedy asset bias 0 asset_solution keep keep_solution
    bias_nonneg bias_le_two σ (fun _ => Finset.mem_univ _) n s
  rwa [sub_zero] at h

/-! ### The strict row bound cannot be dropped -/

/-- Each state is absorbing and pays its own reward. -/
def stay (r : Bool → ℝ) : Model Bool Unit where
  menu := fun _ => Finset.univ
  available := fun _ => Finset.univ_nonempty
  reward := fun s _ => r s
  row := fun s _ => FinDist.pure s

/-- Absorbing rows at distinct states are at distance one, so only `k = 1` holds. -/
theorem stay_rowBound (r : Bool → ℝ) : RowBound (stay r) 1 := by
  unfold RowBound
  intro i j hij _ _ _ _
  cases i <;> cases j <;> first
    | exact (hij rfl).elim
    | norm_num [stay, tv, Fintype.sum_bool, FinDist.pure_pmf]

theorem stay_bellman (r w : Bool → ℝ) (i : Bool) : bellman (stay r) 1 w i = w i + r i := by
  obtain ⟨a, -, ha⟩ := attained (stay r) 1 w i
  rw [ha]
  simp only [score, stay, FinDist.expect_pure, NNReal.coe_one, one_mul]
  ring

/-- Traps paying `1` and `0` admit no average-reward solution. -/
theorem split_no_solution (w : Bool → ℝ) (g : ℝ) :
    ¬ ∀ i, bellman (stay fun s => if s then 1 else 0) 1 w i = w i + g := by
  intro h
  have h₁ := (stay_bellman (fun s => if s then 1 else 0) w true).symm.trans (h true)
  have h₀ := (stay_bellman (fun s => if s then 1 else 0) w false).symm.trans (h false)
  norm_num at h₁ h₀
  linarith

/-- With zero rewards in both traps every function is a bias with gain zero. -/
theorem traps_solution (w : Bool → ℝ) (i : Bool) : bellman (stay 0) 1 w i = w i + 0 := by
  rw [stay_bellman, Pi.zero_apply]

/-- The gain is still unique... -/
theorem traps_gain {w : Bool → ℝ} {g : ℝ} (hw : ∀ i, bellman (stay 0) 1 w i = w i + g) :
    g = 0 :=
  gain_unique (stay 0) (traps_solution 0) hw

/-- ...but two biases need not differ by a constant. -/
theorem traps_not_shift :
    ¬ ∀ w v : Bool → ℝ, (∀ i, bellman (stay 0) 1 w i = w i + 0) →
      (∀ i, bellman (stay 0) 1 v i = v i + 0) → ∃ c : ℝ, ∀ i, v i = c + w i := by
  intro h
  obtain ⟨c, hc⟩ := h 0 (fun i => if i then 1 else 0) (traps_solution 0)
    (traps_solution fun i => if i then 1 else 0)
  have h₁ := hc true
  have h₀ := hc false
  norm_num at h₁ h₀
  linarith

end MathEconLib.Tests.DynamicProgramming.AverageReward
