/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Tactic.NormNum

/-!
# Variance rates for equal one-period earnings distributions

The same stationary distribution of earnings gives variance rate one with
independent draws and zero under deterministic alternation.
-/

open MathEconLib.Probability FinDist Filter Topology

namespace RewardVarianceTest

@[expose] public noncomputable section

/-- One unit earned or lost. -/
def pay (i : Bool) : ℝ := if i then 1 else -1

/-- Conditional second moments obtained by averaging over the next state. -/
def moment (P : Bool → FinDist Bool) : ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun _ z ↦ z ^ 2) (fun _ f i z ↦ (P i).expect fun j ↦ f j (z + pay i))

/-- Fresh, equally likely outcomes each period. -/
def iid : Bool → FinDist Bool := fun _ ↦ FinDist.uniform

/-- The agent alternates between the two jobs. -/
def flip (i : Bool) : FinDist Bool := FinDist.pure (!i)

/-- Independent draws have asymptotic variance one. -/
theorem iid_rate :
    Tendsto (fun n : ℕ ↦ FinDist.uniform.expect (fun i ↦ moment iid n i 0) / n)
      atTop (𝓝 1) := by
  have hs : finMixture FinDist.uniform iid = FinDist.uniform := by
    apply FinDist.ext
    intro i
    rw [finMixture_pmf]
    norm_num [iid, Fintype.sum_bool, uniform_pmf]
  have hv (i : Bool) (_ : 0 < FinDist.uniform.pmf i) :
      pay i + ((iid i).expect pay - pay i) = 0 := by
    norm_num [iid, expect_eq_sum, Fintype.sum_bool, uniform_pmf, pay]
  have h := reward_variance_rate hs hv (moment iid) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have he : FinDist.uniform.expect
      (fun i ↦ (iid i).expect fun j ↦ (pay j - (iid i).expect pay) ^ 2) = 1 := by
    norm_num [iid, expect_eq_sum, Fintype.sum_bool, uniform_pmf, pay]
  rwa [he] at h

/-- Alternation has zero rate and attains the unit root mean square error
bound at horizon one. -/
theorem flip_sharp :
    Tendsto (fun n : ℕ ↦ FinDist.uniform.expect (fun i ↦ moment flip n i 0) / n)
      atTop (𝓝 0) ∧
    (∀ n, √(FinDist.uniform.expect fun i ↦ moment flip n i 0) ≤ 1) ∧
      √(FinDist.uniform.expect fun i ↦ moment flip 1 i 0) = 1 := by
  let v (i : Bool) : ℝ := if i then 1 else 0
  have hs : finMixture FinDist.uniform flip = FinDist.uniform := by
    apply FinDist.ext
    intro i
    rw [finMixture_pmf]
    cases i <;> norm_num [flip, Fintype.sum_bool, uniform_pmf, pure_pmf]
  have hv (i : Bool) (_ : 0 < FinDist.uniform.pmf i) :
      pay i + ((flip i).expect v - v i) = 0 := by
    cases i <;> norm_num [pay, flip, expect_pure, v]
  have he : FinDist.uniform.expect
      (fun i ↦ (flip i).expect fun j ↦ (v j - (flip i).expect v) ^ 2) = 0 := by
    simp [flip, expect_pure, expect_const]
  refine ⟨?_, ?_, ?_⟩
  · have h := reward_variance_rate hs hv (moment flip) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rwa [he] at h
  · intro n
    have h := reward_rms_error hs hv zero_le_one
      (by intro i j _ _; cases i <;> cases j <;> norm_num [v])
      (moment flip) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) n
    simpa [he, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  · have h (i : Bool) : moment flip 1 i 0 = 1 := by
      change (flip i).expect (fun _ ↦ (0 + pay i) ^ 2) = 1
      cases i <;> norm_num [pay, expect_const]
    simp [h, expect_const]

end

end RewardVarianceTest
