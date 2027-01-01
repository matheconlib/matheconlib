/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Approachability.SampledCone
import Mathlib.Tactic.NormNum

/-! # Matching pennies with a reactive opponent and realized payoffs -/

@[expose] public section
namespace MathEconLibTest.SampledCone

open MathEconLib.GameTheory.Approachability MathEconLib.Probability

/-- A match earns one and a mismatch loses one. -/
noncomputable def score (a b : Bool) : ℝ := if a = b then 1 else -1

-- No pure learner move is a response to the positive normal.
example : ¬ ∃ a, ∀ b, score a b ≤ 0 := by
  rintro ⟨a, h⟩
  have := h a
  norm_num [score] at this

-- A fair draw has mean zero against either move but squared payoff one.
theorem fair (b : Bool) :
    FinDist.uniform.expect (fun a ↦ score a b) = 0 := by
  cases b <;> norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    smul_eq_mul, score]

example (b : Bool) : FinDist.uniform.expect (fun a ↦ score a b ^ 2) = 1 := by
  cases b <;> norm_num [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    smul_eq_mul, score]

-- If the opponent sees and copies each current draw, two rounds cost 4 instead of at most 2.
example (a b : Bool) :
    (score a a + score b b) ^ 2 = 4 ∧ (2 : ℝ) * 1 ^ 2 < (score a a + score b b) ^ 2 := by
  norm_num [score]

-- Produce an actual finite path law and specialize the fixed-horizon bound.
example : ∃ play : ℝ → FinDist Bool, ∀ (opp : ℕ → ℝ → Bool) (T : ℕ), 0 < T →
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : FinDist Ω) (S : ℕ → Ω → ℝ) (X : ℕ → Ω → Bool),
      (∀ ω, S 0 ω = 0) ∧
      (∀ n < T, ∀ ω, S (n + 1) ω = S n ω + score (X n ω) (opp n (S n ω))) ∧
      (∀ n < T, ∀ f : ℝ → Bool → ℝ, μ.expect (fun ω ↦ f (S n ω) (X n ω)) =
        μ.expect (fun ω ↦ (play (S n ω)).expect (f (S n ω)))) ∧
      ∀ ε : ℝ, 0 < ε →
        μ.expect (fun ω ↦ if (T * ε) ^ 2 ≤ coneEnergy {0} (S T ω) then (1 : ℝ) else 0) ≤
          1 / (T * ε ^ 2) := by
  have hg (a b) : ‖score a b‖ ≤ 1 := by
    unfold score
    split <;> norm_num
  obtain ⟨play, hplay⟩ := exists_sampled_strategy (convex_singleton (0 : ℝ)) isClosed_singleton
    (Set.mem_singleton 0) (by simp) score hg
    (fun r _ ↦ ⟨FinDist.uniform, fun b ↦ by rw [fair, inner_zero_right]⟩)
  refine ⟨play, fun opp T ht ↦ ?_⟩
  obtain ⟨Ω, inst, μ, S, X, h0, hstep, hdraw⟩ := exists_sampled_path play score opp T
  refine ⟨Ω, inst, μ, S, X, h0, hstep, hdraw, fun ε he ↦ ?_⟩
  have h := hplay μ S (fun n ω ↦ opp n (S n ω)) T h0 (by
    intro n hn f
    simp only [hstep n hn]
    exact hdraw n hn (fun s a ↦ f (s + score a (opp n s))))
  simpa only [one_pow] using sampled_tail μ (S T) ht h he

end MathEconLibTest.SampledCone
