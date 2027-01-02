/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.PathwiseReward
import Mathlib.Tactic.NormNum

/-!
# Boundary tests for cumulative reward caps

Alternating pay has a sharp unit budget. A second chain requires testing
closed walks all the way through the number of states.
-/

open MathEconLib.Probability FinDist

namespace PathwiseRewardTest
public section

/-- Jobs alternate deterministically. -/
@[expose] noncomputable def flip (i : Bool) : FinDist Bool := FinDist.pure (!i)
/-- The two jobs pay opposite deviations. -/
@[expose] noncomputable def pay (i : Bool) : ℝ := if i then 1 else -1

private theorem stationary : finMixture FinDist.uniform flip = FinDist.uniform := by
  apply FinDist.ext
  intro i
  rw [finMixture_pmf]
  cases i <;> norm_num [flip, Fintype.sum_bool, uniform_pmf, pure_pmf]

private theorem centered : FinDist.uniform.expect pay = 0 := by
  norm_num [pay, expect_eq_sum, Fintype.sum_bool, uniform_pmf]

/-- One unit suffices uniformly, and a single departure from true uses it all. -/
theorem flip_budget (B : ℝ) :
    (∀ x : ℕ → Bool, 0 < FinDist.uniform.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (flip (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, pay (x n) ≤ B) ↔ 1 ≤ B := by
  constructor
  · intro h
    have he := h (fun n ↦ decide (n = 0)) (by norm_num [uniform_pmf]) 1 (by
      intro n hn
      have : n = 0 := by omega
      simp [this, flip])
    simpa [pay] using he
  · intro h
    apply (pathwise_le_iff_zero_variance stationary centered B).mpr
    refine ⟨fun i ↦ if i then 1 else 0, ?_, ?_, ?_⟩
    · intro i _
      cases i <;> simp [h, zero_le_one.trans h]
    · intro i _
      cases i <;> norm_num [pay, flip, expect_pure]
    · simp [flip, expect_pure, expect_const]

private noncomputable def row (i : Bool) : FinDist Bool :=
  if i then FinDist.pure false else FinDist.uniform

private noncomputable def law : FinDist Bool :=
  ⟨fun i ↦ if i then 1 / 3 else 2 / 3, by intro i; cases i <;> norm_num,
    by norm_num [Fintype.sum_bool]⟩

private theorem law_pmf (i : Bool) : law i = if i then 1 / 3 else 2 / 3 := rfl

private noncomputable def wage (i : Bool) : ℝ := if i then 2 else -1

-- No positive self-loop, but the two-step return true → false → true earns one.
example :
    (∀ i, 0 < (row i).pmf i → wage i ≤ 0) ∧
    ¬ ∃ B : ℝ, ∀ x : ℕ → Bool, 0 < law.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (row (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, wage (x n) ≤ B := by
  have hs : finMixture law row = law := by
    apply FinDist.ext
    intro i
    rw [finMixture_pmf]
    cases i <;> norm_num [Fintype.sum_bool, law_pmf, row, uniform_pmf, pure_pmf]
  have hc : law.expect wage = 0 := by norm_num [law_pmf, wage, expect_eq_sum, Fintype.sum_bool]
  refine ⟨by intro i; cases i <;> norm_num [row, wage], ?_⟩
  rintro ⟨B, cap⟩
  let x (n : ℕ) := decide (n ≠ 1)
  have bad := ((pathwise_le_iff_short hs hc B).mp cap).2 x (by norm_num [x, law_pmf]) 2
    (by simp) (by
      intro n hn
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> norm_num [x, row, uniform_pmf]) (by simp [x])
  norm_num [Finset.sum_range_succ, x, wage] at bad

-- Without centering, constant losses satisfy a zero upper cap but not a zero absolute cap.
example :
    (∀ N : ℕ, ∑ _ ∈ Finset.range N, (-1 : ℝ) ≤ 0) ∧
      ¬ |∑ _ ∈ Finset.range 1, (-1 : ℝ)| ≤ 0 := by
  exact ⟨fun _ ↦ Finset.sum_nonpos fun _ _ ↦ by norm_num, by norm_num⟩

-- A centered reward can grow outside the support of the chosen law.
example :
    let μ := FinDist.pure false
    let c : Bool → ℝ := fun i ↦ if i then 1 else 0
    μ.expect c = 0 ∧
    (∀ x : ℕ → Bool, 0 < μ.pmf (x 0) → ∀ N : ℕ,
      (∀ n < N, 0 < (FinDist.pure (x n)).pmf (x (n + 1))) →
        ∑ n ∈ Finset.range N, c (x n) ≤ 0) ∧
    (∀ N : ℕ, ∑ _ ∈ Finset.range N, c true = N) := by
  intro μ c
  have hc : μ.expect c = 0 := by simp [μ, c, expect_pure]
  refine ⟨hc, (pathwise_le_iff_potential (finMixture_pure_right μ) hc 0).mpr ?_, by simp [c]⟩
  refine ⟨fun _ ↦ 0, by simp, ?_⟩
  intro i j hi _
  cases i <;> simp_all [μ, c]

end
end PathwiseRewardTest
